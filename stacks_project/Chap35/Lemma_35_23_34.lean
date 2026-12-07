module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.RegularImmersion
import StacksCheckRecall

universe u

open CategoryTheory

/- Printed Stacks fpqc statement is false: `∐ₚ Spec Fₚ → Spec ℤ` is not an immersion but becomes regular after `Spec (∏ₚ ℤₚ) → Spec ℤ`. -/
/- Lemma 35.23.34 (1): the printed fpqc statement is false (for example,
the coproduct of `Spec F_p` over `Spec ℤ` becomes regular after the fpqc cover
`Spec (∏_p ℤ_p) → Spec ℤ`); the corrected fppf statement is checked here. -/
@[stacks 0694] #check
  (AlgebraicGeometry.IsKoszulRegularImmersion.isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsKoszulRegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage)

/- The same correction applies to `H₁`-regular immersions. -/
@[stacks 0694] #check
  (AlgebraicGeometry.IsH1RegularImmersion.isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsH1RegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage)

/- The same correction applies to quasi-regular immersions. -/
@[stacks 0694] #check
  (AlgebraicGeometry.IsQuasiRegularImmersion.isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsQuasiRegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage)
