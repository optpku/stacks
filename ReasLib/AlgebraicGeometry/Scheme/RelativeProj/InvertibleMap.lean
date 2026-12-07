module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing

/-!
# Canonical sections for comparisons with invertible powers

The section map used in the comparison of Stacks 01O9 is the map of the actual Serre
twists. It is already part of a relative-Proj presentation, with its affine `a/1` formula;
neither the twist multiplication nor this map needs to be chosen again.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- The algebra structure already carried by the actual twists of a presentation. -/
def canonicalTwistAlgebra (P : RelativeProjPresentation p) : RelativeProjTwistAlgebra P where
  one := P.twistAlgebra.one
  mul := P.twistAlgebra.mul
  map_one := P.twistAlgebra.map_one
  map_mul := P.twistAlgebra.map_mul
  mul_assoc := P.twistAlgebra.mul_assoc
  one_mul := P.twistAlgebra.one_mul
  mul_one := P.twistAlgebra.mul_one

/-- The canonical multiplicative section map, using the presentation's affine Serre sections. -/
def canonicalSectionHom (P : RelativeProjPresentation p) :
    Scheme.RelativeProjTwist.Hom P.algebra p
      P.canonicalTwistAlgebra.toGradedAlgebraSheaf where
  hom := P.psi
  map_one := P.psi_one
  map_mul := P.psi_mul

/-- Every component of the canonical section map is the original Serre section map. -/
@[simp]
theorem canonicalSectionHom_hom (P : RelativeProjPresentation p) (n : ℕ) :
    P.canonicalSectionHom.hom n = P.psi n := rfl

/-- On every verified affine chart and in every nonnegative degree the canonical map is `a/1`.
This includes the positive degrees above a truncation cutoff. -/
theorem canonicalSectionHom_affine (P : RelativeProjPresentation p) (s : S) (n : ℕ)
    (x : Γ(P.algebra (n : ℤ), ((P.affineChart s).baseOpen : S.Opens))) :
    ((P.canonicalSectionHom.hom n).val.app
        (Opposite.op ((P.affineChart s).baseOpen : S.Opens))).hom x =
      (P.affineChart s).sectionComparison (P.twistAlgebra (n : ℤ)) (n : ℤ)
        (P.twist_affine s n)
        ((P.affineChart s).affineAlgebra.degreeSection n
          ((P.affineChart s).degreePieceSectionsIso n x)) :=
  P.twist_affine_psi s n x

end AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation

namespace AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.StandardBaseChange

variable {X S Y : Scheme.{u}} {p : X ⟶ S}
variable (P : RelativeProjPresentation p) (g : Y ⟶ S) [P.algebra.IsCommutative]

/-- The unique inverse of the specified standard base-change comparison (D1).
The source object and forward map were constructed without using this inverse. -/
def comparisonIso : (sourceRealization P g).Y ≅ CategoryTheory.Limits.pullback p g :=
  letI := comparison_isIso P g
  asIso (comparison P g)

@[simp]
theorem comparisonIso_hom : (comparisonIso P g).hom = comparison P g := rfl

end AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.StandardBaseChange
