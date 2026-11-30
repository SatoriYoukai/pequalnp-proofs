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
base_targets=(checklemma +Mathlib +PEqualNP.Defs)
if [[ "$LINK_N2" = yes ]]; then base_targets+=(+PEqualNP.Library.LRAT.LinkN2); fi
lake build "${base_targets[@]}"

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
: > "$RUNNER_TEMP/pnp-successes"
