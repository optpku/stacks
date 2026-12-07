module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Continuous small-étale pushforward of module sheaves is additive. -/
instance etaleModulePushforward_additive
    {S T : Scheme.{u}} (f : S ⟶ T) (Λ : Type u) [Ring Λ] :
    (etaleModulePushforward f Λ).Additive :=
  etaleModulePushforward_additive_canonical f Λ

end AlgebraicGeometry.Scheme.Etale
