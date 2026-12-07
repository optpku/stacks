module

public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Explicit descent along a local isomorphism

The output section is the sheaf amalgamation of the images of actual local
preimages. It is not selected from an assertion that an inverse map or an
isomorphism exists. The local restriction and factorization formulas pin the
result independently of local choices.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Presheaf.LocalIsoDescent

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {P U F : Cᵒᵖ ⥤ Type w} (η : P ⟶ U) (g : P ⟶ F)
variable [hηs : Presheaf.IsLocallySurjective J η] [hηi : Presheaf.IsLocallyInjective J η]
variable (hF : Presheaf.IsSheaf J F)

/-- Local preimages are sent through the given morphism, on their actual image sieve. -/
def family {T : Cᵒᵖ} (x : U.obj T) :
    Presieve.FamilyOfElements F (Presheaf.imageSieve η x).arrows :=
  (Presieve.FamilyOfElements.localPreimage η x).map g

include hF hηi

/-- Maps into a sheaf identify two lifts with the same image. -/
theorem map_eq_of_app_eq {T : Cᵒᵖ} (p q : P.obj T)
    (h : η.app T p = η.app T q) : g.app T p = g.app T q := by
  apply (((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated _
    (Presheaf.equalizerSieve_mem J η p q h)).ext
  intro V f hf
  simpa only [NatTrans.naturality_apply] using congrArg (g.app (op V)) hf

include hηs

/-- Local injectivity of `η` and separation of `F` make the sent family compatible. -/
theorem family_compatible {T : Cᵒᵖ} (x : U.obj T) :
    (family η g x).Compatible := by
  intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
  change F.map g₁.op (g.app _ (Presheaf.localPreimage η x f₁ h₁)) =
    F.map g₂.op (g.app _ (Presheaf.localPreimage η x f₂ h₂))
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  apply map_eq_of_app_eq J η g hF
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
    Presheaf.app_localPreimage, Presheaf.app_localPreimage]
  simpa only [← Functor.map_comp_apply, ← op_comp] using
    congrArg (fun f => U.map f.op x) h

/-- The unique sheaf amalgamation of the actual local images. -/
def app {T : Cᵒᵖ} (x : U.obj T) : F.obj T :=
  ((isSheaf_iff_isSheaf_of_type J F).mp hF _ (Presheaf.imageSieve_mem J η x)).amalgamate
    (family η g x) (family_compatible J η g hF x)

/-- On every local lift the descended section has the prescribed value. -/
theorem app_restrict {T : Cᵒᵖ} (x : U.obj T) {V : C}
    (f : V ⟶ T.unop) (hf : Presheaf.imageSieve η x f) :
    F.map f.op (app J η g hF x) =
      g.app (op V) (Presheaf.localPreimage η x f hf) :=
  Presieve.IsSheafFor.valid_glue _ (family_compatible J η g hF x) f hf

/-- Every local lift computes the restriction, independently of the chosen preimage. -/
theorem app_restrict_of_lift {T : Cᵒᵖ} (x : U.obj T) {V : C}
    (f : V ⟶ T.unop) (p : P.obj (op V)) (hp : η.app _ p = U.map f.op x) :
    F.map f.op (app J η g hF x) = g.app _ p := by
  rw [app_restrict J η g hF x f ⟨p, hp⟩]
  apply map_eq_of_app_eq J η g hF
  exact (Presheaf.app_localPreimage η x f ⟨p, hp⟩).trans hp.symm

/-- Restriction commutes with this amalgamation by uniqueness of sheaf gluing. -/
theorem app_natural {T V : Cᵒᵖ} (f : T ⟶ V) (x : U.obj T) :
    F.map f (app J η g hF x) = app J η g hF (U.map f x) := by
  apply (((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated _
    (Presheaf.imageSieve_mem J η (U.map f x))).ext
  intro W k hk
  obtain ⟨p, hp⟩ := hk
  rw [← Functor.map_comp_apply]
  change F.map (k ≫ f.unop).op (app J η g hF x) = _
  rw [app_restrict_of_lift J η g hF x (k ≫ f.unop) p (by
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hp)]
  exact (app_restrict_of_lift J η g hF (U.map f x) k p hp).symm

/-- Descent is the natural transformation whose components are the explicit amalgamations. -/
def descend : U ⟶ F where
  app T := TypeCat.ofHom (app J η g hF)
  naturality T V f := by
    ext x
    exact (app_natural J η g hF f x).symm

/-- The constructed descent agrees with the given map on the original presheaf. -/
theorem descend_fac : η ≫ descend J η g hF = g := by
  ext T p
  change app J η g hF (η.app T p) = g.app T p
  simpa using app_restrict_of_lift J η g hF (η.app T p) (𝟙 T.unop) p (by simp)

/-- A morphism into a sheaf is determined by its values on a locally surjective cover. -/
theorem hom_ext (f₁ f₂ : U ⟶ F) (h : η ≫ f₁ = η ≫ f₂) : f₁ = f₂ := by
  ext T x
  apply (((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated _
    (Presheaf.imageSieve_mem J η x)).ext
  intro V f hf
  obtain ⟨p, hp⟩ := hf
  change F.map f.op (f₁.app T x) = F.map f.op (f₂.app T x)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hp]
  exact congrArg (fun k => k.app (op V) p) h

end CategoryTheory.Presheaf.LocalIsoDescent
