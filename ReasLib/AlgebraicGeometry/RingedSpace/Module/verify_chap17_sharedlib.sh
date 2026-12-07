#!/bin/bash
# Chap17 shared lib verification script
# Run this after the machine is free (no other heavy lean builds)
#
# Usage: bash verify_chap17_sharedlib.sh
#
# Expected: all files compile (only sorry warnings), no errors from our changes

set -e
export HOME=/volume/math/users/zcwang
export PATH="$HOME/.elan/bin:$PATH"
cd /volume/math/users/zcwang/stacks_worktree/stacks-new

echo "=== Phase 1: Individual shared lib file compilation ==="
ERRORS=0
for f in \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/Flat.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/Coherent.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/LocallyFree.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/ClosedImmersion.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/TensorUnit.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/TensorPower.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/FlatMorphism.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/Support.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/Derivation.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/Koszul.lean \
  ReasLib/AlgebraicGeometry/RingedSpace/Module/AlgebraSheaf/Basic.lean; do
  echo -n "  $f ... "
  if lake env lean "$f" 2>&1 | grep -q "error"; then
    echo "FAIL"
    ERRORS=$((ERRORS+1))
  else
    echo "OK"
  fi
done
echo "Phase 1: $ERRORS errors"

echo ""
echo "=== Phase 2: Full project build (errors from our changes only) ==="
lake build stacks_project 2>&1 | grep "error" | grep -v "Chap07\|Chap08\|InternalHom\|no such file" | tee /tmp/chap17_build_errors.txt
ERRS=$(wc -l < /tmp/chap17_build_errors.txt)
echo "Phase 2: $ERRS non-preexisting errors"

echo ""
echo "=== Phase 3: Post-build integration test ==="
cp ReasLib/AlgebraicGeometry/RingedSpace/Module/test_sharedlib.lean.bak \
   /tmp/test_chap17_sharedlib.lean
if lake env lean /tmp/test_chap17_sharedlib.lean 2>&1 | grep -q "error"; then
  echo "Phase 3: FAIL (integration test has errors)"
else
  echo "Phase 3: OK (all #check declarations resolve)"
fi

echo ""
echo "=== Summary ==="
echo "Individual compilation errors: $ERRORS"
echo "Build errors (non-preexisting): $ERRS"
