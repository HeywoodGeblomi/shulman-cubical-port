#!/bin/bash
# After run-negcontrols.sh: each control must have been rejected for the RIGHT reason,
# i.e. its log has an error located in its own file with the expected error code
# (not, say, a missing library). Also checks that no control was skipped.
cd "$(dirname "$0")/.."
declare -A want=(
  [N1WrongSplitting]=UnequalTerms
  [N2Postulate]=SafeFlagPostulate
  [N3FalseCoherence]=UnequalTerms
  [N4Hole]=UnsolvedInteractionMetas
  [N5Terminating]=SafeFlagTerminating
  [N6ConstantRetraction]=UnequalTerms
)
rc=0
n=$(ls src/NegControls/*.agda | wc -l)
if [ "$n" -ne "${#want[@]}" ]; then
  echo "expected ${#want[@]} negative controls, found $n"; rc=1
fi
for name in "${!want[@]}"; do
  log=logs/neg-$name.log
  code=${want[$name]}
  if grep -qE "NegControls/$name\.agda:[0-9.,-]+: error: \[$code\]" "$log" 2>/dev/null; then
    echo "[OK] $name: rejected with $code in its own file"
  else
    echo "[BAD] $name: no '$code' error located in NegControls/$name.agda; see $log"; rc=1
  fi
done
exit $rc
