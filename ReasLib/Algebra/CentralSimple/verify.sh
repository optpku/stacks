#!/bin/bash
# Verify the Algebra/CentralSimple shared library compiles.
# Run from the repo root: bash ReasLib/Algebra/CentralSimple/verify.sh

set -e
export HOME=/volume/math/users/zcwang
LAKE=/volume/math/users/zcwang/.elan/bin/lake

echo "=== Building Algebra.CentralSimple shared library ==="
echo "This may take 10-30 minutes on first run (Mathlib elaboration)."
echo ""

# Build leaf files first, then aggregators
targets=(
  "ReasLib.Algebra.CentralSimple.TwoSidedSubmodule"
  "ReasLib.Algebra.CentralSimple.Basic"
  "ReasLib.Algebra.CentralSimple.TensorProduct"
  "ReasLib.Algebra.CentralSimple.BaseChange"
  "ReasLib.Algebra.CentralSimple.Azumaya"
  "ReasLib.Algebra.CentralSimple.SimpleModule.Existence"
  "ReasLib.Algebra.CentralSimple.SimpleModule.Uniqueness"
  "ReasLib.Algebra.CentralSimple.SimpleModule.DirectSum"
  "ReasLib.Algebra.CentralSimple.SimpleModule.Endomorphism"
  "ReasLib.Algebra.CentralSimple.SimpleModule.DoubleCentralizer"
  "ReasLib.Algebra.CentralSimple.BrauerGroup.Group"
  "ReasLib.Algebra.CentralSimple.BrauerGroup.Degree"
  "ReasLib.Algebra.CentralSimple.BrauerGroup.Trivial"
  "ReasLib.Algebra.CentralSimple.BrauerGroup.DivisionRepresentative"
  "ReasLib.Algebra.CentralSimple.SkolemNoether"
  "ReasLib.Algebra.CentralSimple.Centralizer.Simplicity"
  "ReasLib.Algebra.CentralSimple.Centralizer.Dimension"
  "ReasLib.Algebra.CentralSimple.Centralizer.DoubleCentralizer"
  "ReasLib.Algebra.CentralSimple.Centralizer.TensorProduct"
  "ReasLib.Algebra.CentralSimple.Centralizer.MaximalCommutative"
  "ReasLib.Algebra.CentralSimple.Splitting.Basic"
  "ReasLib.Algebra.CentralSimple.Splitting.Criterion"
  "ReasLib.Algebra.CentralSimple.Splitting.MaximalSubfield"
  "ReasLib.Algebra.CentralSimple.Splitting.Degree"
  "ReasLib.Algebra.CentralSimple.Splitting.Separable"
  "ReasLib.Algebra.CentralSimple.Splitting.TFAE"
)

errors=0
for t in "${targets[@]}"; do
  echo -n "Building $t ... "
  if $LAKE build "$t" > /tmp/lake_build_$$.log 2>&1; then
    echo "OK"
  else
    echo "FAIL"
    tail -5 /tmp/lake_build_$$.log
    errors=$((errors+1))
  fi
done

echo ""
echo "=== Results: $errors errors out of ${#targets[@]} targets ==="

if [ $errors -eq 0 ]; then
  echo "All shared library files compile successfully!"
  echo ""
  echo "Now verifying Chap11 bridges..."
  if $LAKE build stacks_project.Chap11 > /tmp/lake_build_$$.log 2>&1; then
    echo "Chap11 aggregator: OK"
  else
    echo "Chap11 aggregator: FAIL"
    tail -10 /tmp/lake_build_$$.log
  fi
fi
