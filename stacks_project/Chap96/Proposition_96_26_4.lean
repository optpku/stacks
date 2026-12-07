module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.Representable

/-!
# Quasi-coherent derived objects on a representable category fibred in groupoids
-/

@[expose] public section

universe u

/- Proposition 96.26.4: let `S` be a scheme and let `𝒳 → (Sch/S)_fppf` be a
category fibred in groupoids representable by an algebraic space `X`. Then
`QC(𝒳)` is canonically equivalent to `D_QCoh(𝒪_X)`.
Both sides of `canonicalQCComparison` use module coefficients in `u + 1`.
The right-derived affine restriction and the commuting comparison with `G`
specify the canonical equivalence; no global smallness assumption is made. -/
@[stacks 0H0K]
#check AlgebraicGeometry.GroupoidsOver.canonicalQCComparison

/- The earlier comparison remains available for the smaller coefficient
category, but is not the unrestricted assertion of 0H0K. -/
#check (AlgebraicGeometry.GroupoidsOver.qcEquivalence :
  ∀ {S : AlgebraicGeometry.Scheme.{u}} (F : AlgebraicGeometry.AlgebraicSpace S)
    (X : AlgebraicGeometry.GroupoidsOver S)
    (e : CategoryTheory.Bicategory.Equivalence F.toGroupoids X),
    CategoryTheory.RLinear.TriangulatedEquivalence ℤ
      (AlgebraicGeometry.GroupoidsOver.SmallQC X)
      (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh F))
