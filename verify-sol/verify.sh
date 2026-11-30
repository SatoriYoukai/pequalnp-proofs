#!/usr/bin/env bash
set -euo pipefail

inputs="$GITHUB_WORKSPACE/inputs/verify-sol"
base="$GITHUB_WORKSPACE/base"
queue="$RUNNER_TEMP/pnp-queue"
mkdir -p "$queue"
git init -q "$base"
git -C "$base" remote add origin https://github.com/open-goat/pequalnp-proofs.git
git -C "$base" sparse-checkout set --no-cone '/*' '!/lean/PEqualNP/Outside/'
git -C "$base" fetch -q --no-tags --depth 1 --filter=blob:none origin "$BASE"
git -C "$base" checkout -q --detach FETCH_HEAD
test "$(git -C "$base" rev-parse HEAD)" = "$BASE"
test ! -e "$base/lean/PEqualNP/Outside"

cd "$base/lean"
if (( $(df -m --output=avail . | awk 'NR==2{print $1}') < 18000 )); then
  sudo rm -rf /usr/local/lib/android /opt/ghc /usr/local/.ghcup /usr/share/swift /opt/hostedtoolcache/CodeQL
fi
export ELAN_HOME="$RUNNER_TEMP/elan"
sh "$base/.github/scripts/install-elan.sh" v4.4.0 \
  0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 \
  "$ELAN_HOME" "$(cat lean-toolchain)"
tc=$(dirname "$("$ELAN_HOME/bin/elan" which lake)")
export PATH="$tc:$PATH" PEQUALNP_REAL_LAKE="$tc/lake" PEQUALNP_HOME="$queue" LAKE_ARTIFACT_CACHE=false
printf 'Canonical base `%s`, inputs `%s`, toolchain `%s`.\n\n' "$BASE" "$GITHUB_SHA" "$(cat lean-toolchain)" | tee -a "$GITHUB_STEP_SUMMARY"
df -h .
lake exe cache get
lake build checklemma +Mathlib +PEqualNP.Defs

# Match the authoritative workflow's disk reserve when adding swap for Mathlib verification.
disk=$(df -m --output=avail,target / /mnt | awk 'NR>1' | sort -rn | awk 'NR==1{print $2}')
available=$(df -m --output=avail "$disk" | awk 'NR==2{print $1}')
swap_mb=$((available - 6144))
if ((swap_mb > 12288)); then swap_mb=12288; fi
if ((swap_mb >= 1024)); then
  swapfile="${disk%/}/pnp-sol.swap"
  sudo fallocate -l "${swap_mb}M" "$swapfile"
  sudo chmod 600 "$swapfile"
  sudo mkswap "$swapfile"
  sudo swapon "$swapfile"
fi
df -h .
free -h

mkdir -p PEqualNP/Outside
printf '| Candidate | Lean exit | Checker exit | Verdict | Candidate SHA-256 | Statement SHA-256 |\n|---|---:|---:|---|---|---|\n' >> "$GITHUB_STEP_SUMMARY"
all_ok=0
count=0
while IFS=$'\t' read -r module kind budget; do
  [[ "$module" =~ ^[A-Za-z][A-Za-z0-9_]+$ && "$kind" =~ ^(check|refute|reduce)$ && "$budget" =~ ^[1-9][0-9]{0,3}$ ]]
  candidate="$inputs/candidates/$module.lean"
  statement="$inputs/statements/$module.txt"
  target="PEqualNP/Outside/$module.lean"
  test -f "$candidate" && test ! -L "$candidate" && test -f "$statement" && test ! -L "$statement"
  candidate_hash=$(sha256sum "$candidate" | cut -d' ' -f1)
  statement_hash=$(sha256sum "$statement" | cut -d' ' -f1)
  echo "Testing $module ($kind): candidate $candidate_hash, statement $statement_hash"
  install -m 644 "$candidate" "$target"
  started=$SECONDS
  lean_exit=0
  timeout -k 15s "${budget}s" lake build "+PEqualNP.Outside.$module" \
    < /dev/null > "$RUNNER_TEMP/lean-$module.log" 2>&1 || lean_exit=$?
  checker_exit=skipped
  verdict=compile-failed
  if ((lean_exit == 0)); then
    checker_exit=0
    remaining=$((budget - (SECONDS - started)))
    if ((remaining > 0)); then
      timeout -k 15s "${remaining}s" node "$base/tools/check-lean.mjs" "$base/lean/$target" "$statement" "$kind" \
        < /dev/null > "$RUNNER_TEMP/checker-$module.log" 2>&1 || checker_exit=$?
    else
      checker_exit=124
      echo 'Candidate time budget expired after compile.' > "$RUNNER_TEMP/checker-$module.log"
    fi
    if [[ "$checker_exit" == 0 ]] && grep -q '^ACCEPTED\b' "$RUNNER_TEMP/checker-$module.log"; then
      verdict=ACCEPTED
    else
      verdict=checker-no-acceptance
    fi
  fi
  printf '| `%s` | %s | %s | %s | `%s` | `%s` |\n' "$module" "$lean_exit" "$checker_exit" "$verdict" "$candidate_hash" "$statement_hash" | tee -a "$GITHUB_STEP_SUMMARY"
  log_pause=$(openssl rand -hex 16)
  echo "::stop-commands::$log_pause"
  tail -n 40 "$RUNNER_TEMP/lean-$module.log"
  if [[ "$checker_exit" != skipped ]]; then tail -n 60 "$RUNNER_TEMP/checker-$module.log"; fi
  echo "::$log_pause::"
  if [[ "$verdict" != ACCEPTED ]]; then all_ok=1; fi
  count=$((count + 1))
done < "$inputs/manifest.tsv"
((count > 0))
exit "$all_ok"
