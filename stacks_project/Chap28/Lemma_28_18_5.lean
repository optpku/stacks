module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.OpenImmersion
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 28.18.5: if `j : U ⟶ V` is an open immersion of quasi-affine schemes, then the square
with top arrow `U.toSpecΓ`, bottom arrow `j ≫ V.toSpecΓ`, left arrow `𝟙 U`, and
right arrow `AlgebraicGeometry.Spec.map j.appTop` is cartesian. -/
@[stacks 0ARY] #check
  (AlgebraicGeometry.Scheme.isPullback_toSpecΓ_toSpecΓ_of_isOpenImmersion :
    ∀ {U V : AlgebraicGeometry.Scheme.{u}} (j : U ⟶ V)
      [AlgebraicGeometry.IsOpenImmersion j] [U.IsQuasiAffine] [V.IsQuasiAffine],
      IsPullback (𝟙 U) U.toSpecΓ (j ≫ V.toSpecΓ)
        (AlgebraicGeometry.Spec.map j.appTop))
