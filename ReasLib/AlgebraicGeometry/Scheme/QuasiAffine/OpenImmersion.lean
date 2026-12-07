module

public import Mathlib.AlgebraicGeometry.QuasiAffine

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- For an open immersion `j : U ⟶ V` of quasi-affine schemes, pulling back the induced
morphism on spectra of global sections along `j ≫ V.toSpecΓ` gives `U`, with projections
`𝟙 U` and `U.toSpecΓ` (Stacks, Tag 0ARY). -/
theorem isPullback_toSpecΓ_toSpecΓ_of_isOpenImmersion
    {U V : Scheme.{u}} (j : U ⟶ V) [IsOpenImmersion j]
    [U.IsQuasiAffine] [V.IsQuasiAffine] :
    IsPullback (𝟙 U) U.toSpecΓ (j ≫ V.toSpecΓ) (Spec.map j.appTop) := sorry

end AlgebraicGeometry.Scheme
