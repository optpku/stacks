module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Unramified.LocalStructure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local

/-!
# Étale morphisms are locally quasi-finite
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

/-- An étale morphism of schemes is locally quasi-finite. -/
theorem locallyQuasiFinite {X S : Scheme.{u}} {f : X ⟶ S} (h : Etale f) :
    LocallyQuasiFinite f := by
  constructor
  intro V hV W hW e
  have hEtale := (HasRingHomProperty.iff_appLE (P := @Etale)).mp h ⟨V, hV⟩ ⟨W, hW⟩ e
  letI : Algebra Γ(S, V) Γ(X, W) := (f.appLE V W e).hom.toAlgebra
  letI : Algebra.Etale Γ(S, V) Γ(X, W) := hEtale
  exact inferInstanceAs (Algebra.QuasiFinite Γ(S, V) Γ(X, W))

/-- Étale morphisms have the canonical locally quasi-finite structure. -/
instance instLocallyQuasiFinite {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] :
    LocallyQuasiFinite f :=
  locallyQuasiFinite (inferInstance : Etale f)

end AlgebraicGeometry.Etale
