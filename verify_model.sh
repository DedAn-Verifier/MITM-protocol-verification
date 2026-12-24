#!/usr/bin/env bash
set -uo pipefail
usage() {
cat <<'HELP'
Usage: verify_model.sh MODEL.pml [RESULTS_ROOT]

Verify all named inline LTL properties in one Promela model.
  MODEL.pml     Path to the model (required)
  RESULTS_ROOT  Exact output directory (default: MODEL-YYYYMMDD_HHMMSS
                alongside the source model)
  -h, --help    Show this help and exit

Examples:
  ./verify_model.sh sts_basic_spec_aligned.pml
  ./verify_model.sh sts_basic_spec_aligned.pml ../results/single
HELP
}
if [[ "${1:-}" == '-h' || "${1:-}" == '--help' ]]; then usage; exit 0; fi
[[ $# -ge 1 && $# -le 2 ]] || { usage >&2; exit 2; }
SOURCE="$(realpath "$1")"
[[ -f "$SOURCE" && "$SOURCE" == *.pml ]] || { echo "Missing model: $1" >&2; exit 2; }
MODEL="$(basename "$SOURCE")"; BASE="${MODEL%.pml}"
OUT="$(realpath -m "${2:-$(dirname "$SOURCE")/${BASE}-$(date +%Y%m%d_%H%M%S)}")"
for cmd in spin gcc; do command -v "$cmd" >/dev/null 2>&1 || { echo "Missing command: $cmd" >&2; exit 2; }; done
mkdir -p "$OUT/$BASE"
cp "$SOURCE" "$OUT/$BASE/$MODEL"
CSV="$OUT/results.csv"
[[ -f "$CSV" ]] || printf 'model;property;errors;depth;states;result;exit_code;log;trail_replay\n' > "$CSV"
if [[ ! -f "$OUT/environment.txt" ]]; then
 { date -Is; spin -V; gcc --version | head -n 1; printf '\nRepository:\n  Commit hash (git rev-parse HEAD): '; git -C "$(dirname "$SOURCE")" rev-parse HEAD 2>/dev/null || true; printf '  Working tree status (git status --short):\n'; git -C "$(dirname "$SOURCE")" status --short 2>/dev/null || true; } > "$OUT/environment.txt"
fi
mapfile -t PROPERTIES < <(sed -nE 's/^[[:space:]]*ltl[[:space:]]+([A-Za-z_][A-Za-z_0-9]*)[[:space:]]*\{.*/\1/p' "$SOURCE" | sort -u)
if (( ${#PROPERTIES[@]} == 0 )); then echo "No named inline LTL properties: $MODEL" | tee "$OUT/$BASE/notice.txt"; exit 0; fi
for PROPERTY in "${PROPERTIES[@]}"; do
 DIR="$OUT/$BASE/$PROPERTY"; mkdir -p "$DIR"; LOG="$DIR/verification.log"
 (cd "$DIR" && spin -search -ltl "$PROPERTY" "../$MODEL") > "$LOG" 2>&1; RC=$?
 ERRORS="$(sed -n 's/.*depth reached [0-9][0-9]*, errors: \([0-9][0-9]*\).*/\1/p' "$LOG" | tail -n 1)"
 DEPTH="$(sed -n 's/.*depth reached \([0-9][0-9]*\), errors:.*/\1/p' "$LOG" | tail -n 1)"
 STATES="$(sed -n 's/^[[:space:]]*\([0-9][0-9]*\) states, stored.*/\1/p' "$LOG" | tail -n 1)"
 if [[ -z "$ERRORS" ]]; then RESULT=INCOMPLETE
 elif (( ERRORS > 0 )); then RESULT=FAIL
 elif (( RC != 0 )) || grep -Eiq 'search not completed|out of memory|depth limit reached|error:|fatal error:' "$LOG"; then RESULT=INCOMPLETE
 else RESULT=PASS; fi
 TRAIL=""
 if [[ -f "$DIR/$MODEL.trail" ]]; then TRAIL="$DIR/$MODEL.trail"
 elif [[ -f "$OUT/$BASE/$MODEL.trail" ]]; then TRAIL="$DIR/$MODEL.trail"; mv "$OUT/$BASE/$MODEL.trail" "$TRAIL"; fi
 REPLAY=""
 if [[ -n "$TRAIL" ]]; then REPLAY="$DIR/counterexample.txt"; (cd "$DIR" && spin -t -p -g -l -k "$TRAIL" "../$MODEL") > "$REPLAY" 2>&1 || true; fi
 rm -f -- "$DIR/pan" "$DIR/_spin_nvr.tmp"
 printf '%s;%s;%s;%s;%s;%s;%s;%s;%s\n' "$MODEL" "$PROPERTY" "${ERRORS:-NA}" "${DEPTH:-NA}" "${STATES:-NA}" "$RESULT" "$RC" "$LOG" "$REPLAY" >> "$CSV"
 echo "$MODEL :: $PROPERTY => $RESULT (errors=${ERRORS:-NA})"
done
echo "Results: $CSV"
