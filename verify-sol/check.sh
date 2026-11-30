#!/usr/bin/env bash
set -euo pipefail
module=$1
kind=check
budget=$2
source_sha=$3
statement_sha=$4
inputs="$GITHUB_WORKSPACE/inputs/verify-sol"
base="$GITHUB_WORKSPACE/base"
export ELAN_HOME="$RUNNER_TEMP/elan"
cd "$base/lean"
tc=$(dirname "$("$ELAN_HOME/bin/elan" which lake)")
export PATH="$tc:$PATH" PEQUALNP_REAL_LAKE="$tc/lake" PEQUALNP_HOME="$RUNNER_TEMP/pnp-queue" LAKE_ARTIFACT_CACHE=false
[[ "$module" =~ ^[A-Za-z][A-Za-z0-9_]+$ && "$kind" =~ ^(check|refute|reduce)$ && "$budget" =~ ^[1-9][0-9]{0,3}$ ]]
candidate="$inputs/candidates/$module.lean"
statement="$inputs/statements/$module.txt"
target="PEqualNP/Outside/$module.lean"
test -f "$candidate" && test ! -L "$candidate" && test -f "$statement" && test ! -L "$statement"
candidate_hash=$(sha256sum "$candidate" | cut -d' ' -f1)
statement_hash=$(sha256sum "$statement" | cut -d' ' -f1)
test "$candidate_hash" = "$source_sha"
test "$statement_hash" = "$statement_sha"
echo "Testing $module ($kind): candidate $candidate_hash, statement $statement_hash"
run_scoped() {
  local phase=$1 limit=$2
  shift 2
  local unit="pnp-${module}-${phase}"
  local code=0
  timeout -k 25s "${limit}s" sudo systemd-run --quiet --scope --collect --unit="$unit" \
    -p MemoryHigh=10G -p MemoryMax=12G -p MemorySwapMax=5G \
    --uid="$(id -u)" --gid="$(id -g)" \
    /usr/bin/env -i "HOME=$HOME" LANG=C.UTF-8 "PATH=$PATH" \
    "PEQUALNP_REAL_LAKE=$PEQUALNP_REAL_LAKE" "PEQUALNP_HOME=$PEQUALNP_HOME" \
    LAKE_ARTIFACT_CACHE=false /bin/bash -c 'cd "$1"; shift; exec "$@"' _ "$PWD" "$@" || code=$?
  if [[ "$code" != 0 ]]; then
    sudo systemctl kill --kill-whom=all --signal=KILL "$unit.scope" >/dev/null 2>&1 || true
  fi
  return "$code"
}

install -m 644 "$candidate" "$target"
now=$(date +%s)
remaining_wall=$(( $(date -ud '2026-11-30 18:54:00 UTC' +%s) - now ))
if ((remaining_wall <= 0)); then exit 124; fi
if ((budget > remaining_wall)); then budget=$remaining_wall; fi
lean_exit=0
run_scoped compile "$budget" lake build "+PEqualNP.Outside.$module" \
  < /dev/null > "$RUNNER_TEMP/lean-$module.log" 2>&1 || lean_exit=$?
checker_exit=skipped
verdict=compile-failed
if ((lean_exit == 0)); then
  checker_exit=0
  remaining=$(( $(date -ud '2026-11-30 18:54:00 UTC' +%s) - $(date +%s) ))
  if ((remaining > 1200)); then remaining=1200; fi
  if ((remaining > 0)); then
    run_scoped verifier "$remaining" node "$base/tools/check-lean.mjs" "$base/lean/$target" "$statement" "$kind" \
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
if [[ "$verdict" = ACCEPTED ]]; then
  echo "$module" >> "$RUNNER_TEMP/pnp-successes"
else
  echo "::error title=$module::$verdict, Lean $lean_exit, checker $checker_exit"
  exit 1
fi
