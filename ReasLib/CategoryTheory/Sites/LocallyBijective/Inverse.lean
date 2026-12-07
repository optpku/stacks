module

public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Inverting locally bijective maps by descent

The reverse section function glues preimages on the specified image sieve.
Its local preimages are taken from membership in that sieve, rather than from
a global surjectivity certificate.  This exposes the descent construction used
inside Mathlib's locally bijective isomorphism criterion.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F G : Sheaf J (Type w)} (φ : F ⟶ G)
variable [IsLocallyInjective φ]

/-- The local preimages on the actual image sieve form a compatible family. -/
theorem localPreimage_compatible (U : Cᵒᵖ) (s : G.obj.obj U) :
    (Presieve.FamilyOfElements.localPreimage φ.hom s).Compatible := by
  intro Y₁ Y₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
  apply ((isLocallyInjective_iff_injective φ).mp inferInstance) (op W)
  have e₁ := NatTrans.naturality_apply φ.hom g₁.op
    (Presheaf.localPreimage φ.hom s f₁ hf₁)
  have e₂ := NatTrans.naturality_apply φ.hom g₂.op
    (Presheaf.localPreimage φ.hom s f₂ hf₂)
  have e₃ := congr_arg (G.obj.map g₁.op)
    (Presheaf.app_localPreimage φ.hom s f₁ hf₁)
  have e₄ := congr_arg (G.obj.map g₂.op)
    (Presheaf.app_localPreimage φ.hom s f₂ hf₂)
  refine e₁.trans (e₃.trans (Eq.trans ?_ (e₄.symm.trans e₂.symm)))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  simp only [← op_comp, h]

variable [IsLocallySurjective φ]

/-- Glue preimages on the specified image sieve using the source sheaf's descent. -/
def localInverseSection (U : Cᵒᵖ) (s : G.obj.obj U) : F.obj.obj U :=
  (((isSheaf_iff_isSheaf_of_type J F.obj).mp F.property) _
    (Presheaf.imageSieve_mem J φ.hom s)).amalgamate
      (Presieve.FamilyOfElements.localPreimage φ.hom s)
      (localPreimage_compatible φ U s)

/-- The glued section restricts to the chosen preimage on every image-sieve arrow. -/
theorem localInverseSection_restrict (U : Cᵒᵖ) (s : G.obj.obj U)
    {V : C} (g : V ⟶ U.unop) (hg : Presheaf.imageSieve φ.hom s g) :
    F.obj.map g.op (localInverseSection φ U s) =
      Presheaf.localPreimage φ.hom s g hg := by
  exact (((isSheaf_iff_isSheaf_of_type J F.obj).mp F.property) _
    (Presheaf.imageSieve_mem J φ.hom s)).valid_glue
      (localPreimage_compatible φ U s) g hg

/-- Descent maps the glued local preimages back to the original section. -/
@[simp]
theorem localInverseSection_image (U : Cᵒᵖ) (s : G.obj.obj U) :
    φ.hom.app U (localInverseSection φ U s) = s := by
  apply (((isSheaf_iff_isSheaf_of_type J G.obj).mp G.property).isSeparated _
    (Presheaf.imageSieve_mem J φ.hom s)).ext
  intro V g hg
  rw [← NatTrans.naturality_apply, localInverseSection_restrict φ U s g hg]
  exact Presheaf.app_localPreimage φ.hom s g hg

/-- The glued section is the unique global preimage, independently of representatives. -/
theorem localInverseSection_eq (U : Cᵒᵖ) (s : G.obj.obj U) (t : F.obj.obj U)
    (ht : φ.hom.app U t = s) : localInverseSection φ U s = t := by
  apply ((isLocallyInjective_iff_injective φ).mp inferInstance) U
  exact (localInverseSection_image φ U s).trans ht.symm

/-- Every local representative with the specified image is the restriction of descent.
In particular, changing preimage choices on any covering sieve has no effect. -/
theorem localInverseSection_restrict_eq (U : Cᵒᵖ) (s : G.obj.obj U)
    {V : C} (g : V ⟶ U.unop) (t : F.obj.obj (op V))
    (ht : φ.hom.app (op V) t = G.obj.map g.op s) :
    F.obj.map g.op (localInverseSection φ U s) = t := by
  apply ((isLocallyInjective_iff_injective φ).mp inferInstance) (op V)
  rw [NatTrans.naturality_apply, localInverseSection_image]
  exact ht.symm

/-- The local inverse commutes with every restriction map. -/
theorem localInverseSection_naturality {U V : Cᵒᵖ} (g : U ⟶ V)
    (s : G.obj.obj U) :
    F.obj.map g (localInverseSection φ U s) =
      localInverseSection φ V (G.obj.map g s) := by
  apply ((isLocallyInjective_iff_injective φ).mp inferInstance) V
  rw [NatTrans.naturality_apply, localInverseSection_image, localInverseSection_image]

/-- The reverse map has the explicit local-preimage-and-gluing section functions. -/
def localInverse : G ⟶ F where
  hom :=
    { app := fun U ↦ TypeCat.ofHom (localInverseSection φ U)
      naturality := by
        intro U V g
        ext s
        exact (localInverseSection_naturality φ g s).symm }

@[simp]
theorem localInverse_app (U : Cᵒᵖ) (s : G.obj.obj U) :
    (localInverse φ).hom.app U s = localInverseSection φ U s := rfl

/-- Local uniqueness makes descent independent of the local representative choices. -/
theorem hom_localInverse : φ ≫ localInverse φ = 𝟙 F := by
  apply Sheaf.hom_ext
  ext U s
  exact localInverseSection_eq φ U (φ.hom.app U s) s rfl

/-- The local image-sieve specification recovers the given section after descent. -/
theorem localInverse_hom : localInverse φ ≫ φ = 𝟙 G := by
  apply Sheaf.hom_ext
  ext U s
  exact localInverseSection_image φ U s

/-- A locally bijective map with its explicitly constructed reverse by descent. -/
def isoOfLocallyBijective : F ≅ G where
  hom := φ
  inv := localInverse φ
  hom_inv_id := hom_localInverse φ
  inv_hom_id := localInverse_hom φ

end CategoryTheory.Sheaf
