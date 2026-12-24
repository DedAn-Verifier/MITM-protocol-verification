#!/usr/bin/env bash
set -uo pipefail
usage() {
cat <<'HELP'
Usage: verify_all_models.sh [PREFIX] [MODEL_DIRECTORY] [OUTPUT_BASE_DIRECTORY] [MODEL1.pml ...]

Verify all .pml models, or only the explicitly listed models.
  PREFIX                    Result directory prefix (default: Models)
  MODEL_DIRECTORY           Directory containing .pml files (default: .)
  OUTPUT_BASE_DIRECTORY  Base directory in which the timestamped results folder is created (default: parent of MODEL_DIRECTORY)
  MODEL1.pml ...            Optional model filenames; if omitted, process all .pml files
  -h, --help                Show this help and exit

Results directory: OUTPUT_BASE_DIRECTORY/PREFIX-YYYYMMDD_HHMMSS

Examples:
  ./verify_all_models.sh
  ./verify_all_models.sh STS-test . .. sts_basic_spec_aligned.pml sts_uncoupled_authentication_mutation.pml
HELP
}
if [[ "${1:-}" == '-h' || "${1:-}" == '--help' ]]; then usage; exit 0; fi
PREFIX="${1:-Models}"
[[ "$PREFIX" != */* && "$PREFIX" != '.' && "$PREFIX" != '..' ]] || { echo 'Invalid prefix' >&2; exit 2; }
REPO="$(realpath "${2:-.}")"
[[ -d "$REPO" ]] || { echo "Missing model directory: $REPO" >&2; exit 2; }
PARENT="$(realpath -m "${3:-$REPO/..}")"
OUT="$PARENT/${PREFIX}-$(date +%Y%m%d_%H%M%S)"
SINGLE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/verify_model.sh"
[[ -f "$SINGLE" ]] || { echo "Missing $SINGLE" >&2; exit 2; }
MODELS=()
if (( $# > 3 )); then
 shift 3
 for name in "$@"; do
  [[ "$name" == *.pml && "$name" == "$(basename "$name")" && -f "$REPO/$name" ]] || { echo "Invalid model: $name" >&2; exit 2; }
  MODELS+=("$REPO/$name")
 done
else
 mapfile -d '' MODELS < <(find "$REPO" -maxdepth 1 -type f -name '*.pml' -print0 | sort -z)
fi
(( ${#MODELS[@]} > 0 )) || { echo 'No models found' >&2; exit 2; }
mkdir -p "$OUT"
FAILURES=0
for MODEL in "${MODELS[@]}"; do bash "$SINGLE" "$MODEL" "$OUT" || FAILURES=$((FAILURES + 1)); done
echo "Results: $OUT/results.csv"
(( FAILURES == 0 )) || exit 1
