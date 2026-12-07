module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

#check @AlgebraicGeometry.Scheme.RelativeProjTwist.CanonicalPresentation
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.CanonicalTwists
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwist
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwist.algebraCompatibility_spec
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison.IsCompatible
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison.compatibility_spec
#check @AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison.thetaGradedIso_hom_app

/- Lemma 27.20.1. The families are the Serre twists obtained from the actual
associated-module construction on affine section models, with their canonical psi.
Compatibility in the conclusion includes over-S, the section diagrams on every
base open in every nonnegative degree, and unit/multiplication in all integer degrees. -/
@[stacks 02NC] #check
  (AlgebraicGeometry.Scheme.Hom.relativeProjPresentationTwistComparisonExists :
    ∀ {S X Y : AlgebraicGeometry.Scheme.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
      (P : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p)
      (P' : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p')
      (L : S.Modules) [AlgebraicGeometry.Scheme.Modules.Invertible L]
      (C : P.CanonicalTwists) (C' : P'.CanonicalTwists)
      (hTwist : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwist P P' L),
      ∃ c : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison P P' L,
        AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison.IsCompatible
          C C' hTwist c)
