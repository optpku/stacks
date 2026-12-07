module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Picard
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Regular
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Linear equivalence and Weil divisor classes

The Picard characterization belongs to `Divisor.LinearEquivalence` for arbitrary schemes.
The Weil comparison needs a locally Noetherian integral scheme; its converse uses normality.
The classical smooth projective curve statement is retained as a specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- On a locally Noetherian integral normal scheme, linear equivalence is equality of the
images of the associated Picard classes in the Weil divisor class group. Normality is needed
for the reverse implication, via injectivity of the Picard-to-class-group comparison. -/
theorem linearlyEquivalent_iff_weilDivisorClass_eq_of_isNormal
    (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X] (hX : X.isNormal)
    (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] :
    linearlyEquivalent X D E ↔
      Scheme.picardToWeilDivisorClassGroup X (Scheme.Modules.picardClass D.associatedSheaf) =
        Scheme.picardToWeilDivisorClassGroup X (Scheme.Modules.picardClass E.associatedSheaf) := by
  rw [linearlyEquivalent_iff_picardClass_eq]
  exact ⟨congrArg (Scheme.picardToWeilDivisorClassGroup X),
    fun h ↦ Scheme.injective_picardToWeilDivisorClassGroup X hX h⟩

/-- On a smooth projective curve, linear equivalence is equality of the associated Weil divisor
class-group images. -/
theorem linearlyEquivalent_iff_weilDivisorClass_eq
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D E : X.left.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] :
    let toCl := @Scheme.picardToWeilDivisorClassGroup X.left
      (LocallyOfFiniteType.isLocallyNoetherian X.hom) inferInstance
    linearlyEquivalent X.left D E ↔
      toCl (Scheme.Modules.picardClass D.associatedSheaf) =
        toCl (Scheme.Modules.picardClass E.associatedSheaf) := by
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact linearlyEquivalent_iff_weilDivisorClass_eq_of_isNormal X.left
    (Scheme.Regular.isNormal (Scheme.Hom.regular_of_smooth_over_field X.hom)) D E

end AlgebraicGeometry.Scheme.IdealSheafData
