module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DirectImage
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Adjunction.Triple

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u u₁ v₁

namespace AlgebraicGeometry.Scheme

namespace ProEt

variable {U X : Scheme.{u}}

/-- Postcomposition with an open immersion is full on small pro-étale sites. -/
instance restriction_full_of_isOpenImmersion (j : U ⟶ X) [IsOpenImmersion j] :
    (restriction j).Full where
  map_surjective {V W} g := by
    refine ⟨MorphismProperty.Over.homMk g.left ?_, ?_⟩
    · apply (cancel_mono j).mp
      have h := MorphismProperty.Over.w g
      change g.left ≫ (W.hom ≫ j) = V.hom ≫ j at h
      exact (Category.assoc g.left W.hom j).trans h
    · exact MorphismProperty.Over.Hom.ext rfl

/-- Postcomposition with an open immersion is faithful on small pro-étale sites. -/
instance restriction_faithful_of_isOpenImmersion (j : U ⟶ X) [IsOpenImmersion j] :
    (restriction j).Faithful where
  map_injective h := MorphismProperty.Over.Hom.ext
    (congrArg (fun k => k.left) h)

/-- The proposition that pro-étale restriction along an open immersion is fully
faithful. -/
theorem restrictionFullyFaithful_of_isOpenImmersion
    (j : U ⟶ X) [IsOpenImmersion j] :
    Nonempty (restriction j).FullyFaithful :=
  ⟨Functor.FullyFaithful.ofFullyFaithful (restriction j)⟩

variable (j : U ⟶ X) [IsOpenImmersion j]
variable (A : Type u₁) [Category.{v₁} A]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical isomorphism `j⁻¹ j_* ≅ id` along an open immersion of schemes:
the counit of the restriction/direct-image adjunction. Its inverse is lifted
from the presheaf right Kan extension counit, whose invertibility is proved
in mathlib. -/
def directImage_comp_restrictionSheaf_isoId
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    directImage j A ⋙ restrictionSheaf j A ≅ 𝟭 (Sheaf (topology U) A) :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _
      (asIso (((restriction j).op.ranAdjunction A).counit.app F.obj)))
    (fun f => Sheaf.hom_ext
      (((restriction j).op.ranAdjunction A).counit.naturality f.hom))

/-- The forward map of `j⁻¹ j_* ≅ id` is the adjunction counit. -/
@[simp]
theorem directImage_comp_restrictionSheaf_isoId_hom
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    (directImage_comp_restrictionSheaf_isoId j A).hom =
      (directImage_adjunction j A).counit := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  exact (Functor.sheafAdjunctionCocontinuous_counit_app_hom
    (restriction j) A (topology U) (topology X) F).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse is the inverse of the presheaf right Kan extension counit.
Its invertibility follows from full faithfulness of the site functor, without
selecting an inverse from a sheaf-level `IsIso` obligation. -/
@[simp]
theorem directImage_comp_restrictionSheaf_isoId_inv_app_hom
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F]
    (F : Sheaf (topology U) A) :
    ((directImage_comp_restrictionSheaf_isoId j A).inv.app F).hom =
      inv (((restriction j).op.ranAdjunction A).counit.app F.obj) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion of schemes, the counit of the restriction and
direct-image adjunction is an isomorphism. -/
@[stacks 09BN, instance]
instance directImage_counit_isIso_of_isOpenImmersion
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    IsIso (directImage_adjunction j A).counit := by
  rw [← directImage_comp_restrictionSheaf_isoId_hom j A]
  infer_instance

/-- For an open immersion of schemes, the unit of the extension-by-zero and
restriction adjunction is an isomorphism. -/
@[stacks 09BN, instance]
instance extensionByZero_unit_isIso_of_isOpenImmersion
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify (topology U) A] [HasWeakSheafify (topology X) A]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseLeftKanExtension F]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    IsIso (extensionByZero_adjunction j A).unit := by
  let t : Adjunction.Triple (extensionByZero j A) (restrictionSheaf j A)
      (directImage j A) :=
    ⟨extensionByZero_adjunction j A, directImage_adjunction j A⟩
  exact t.isIso_unit_iff_isIso_counit.mpr
    (directImage_counit_isIso_of_isOpenImmersion j A)

/-- The proposition that extension by zero along an open immersion of schemes
is fully faithful. -/
@[stacks 09BN]
theorem extensionByZeroFullyFaithful_of_isOpenImmersion
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify (topology U) A] [HasWeakSheafify (topology X) A]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseLeftKanExtension F]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    Nonempty (extensionByZero j A).FullyFaithful :=
  ⟨(extensionByZero_adjunction j A).fullyFaithfulLOfIsIsoUnit⟩

/-- The proposition that direct image along an open immersion of schemes is
fully faithful. -/
@[stacks 09BN]
theorem directImageFullyFaithful_of_isOpenImmersion
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    Nonempty (directImage j A).FullyFaithful :=
  ⟨(directImage_adjunction j A).fullyFaithfulROfIsIsoCounit⟩

/-- The canonical isomorphism `id ≅ j⁻¹ j_!` along an open immersion of schemes:
the unit of the extension-by-zero/restriction adjunction. The inverse is
constructed using the adjoint of the right Kan extension counit's inverse. -/
def idIso_extensionByZero_comp_restrictionSheaf
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify (topology U) A] [HasWeakSheafify (topology X) A]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseLeftKanExtension F]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    𝟭 (Sheaf (topology U) A) ≅ extensionByZero j A ⋙ restrictionSheaf j A :=
  NatIso.ofComponents (fun F =>
    let e := directImage_comp_restrictionSheaf_isoId j A
    let g := ((extensionByZero_adjunction j A).homEquiv F
      ((directImage j A).obj F)).symm (e.inv.app F)
    have hg : (extensionByZero_adjunction j A).unit.app F ≫
        (restrictionSheaf j A).map g = e.inv.app F :=
      ((extensionByZero_adjunction j A).homEquiv_unit F
        ((directImage j A).obj F) g).symm.trans (Equiv.apply_symm_apply _ _)
    have h : (extensionByZero_adjunction j A).unit.app F ≫
        ((restrictionSheaf j A).map g ≫ e.hom.app F) = 𝟙 F := by
      rw [← Category.assoc, hg]
      exact e.inv_hom_id_app F
    { hom := (extensionByZero_adjunction j A).unit.app F
      inv := (restrictionSheaf j A).map g ≫ e.hom.app F
      hom_inv_id := h
      inv_hom_id := by
        apply (cancel_epi ((extensionByZero_adjunction j A).unit.app F)).mp
        simp only [← Category.assoc, h, Category.comp_id]
        exact Category.id_comp _ })
    (fun f => (extensionByZero_adjunction j A).unit.naturality f)

/-- The forward map of `id ≅ j⁻¹ j_!` is the adjunction unit. -/
@[simp]
theorem idIso_extensionByZero_comp_restrictionSheaf_hom
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify (topology U) A] [HasWeakSheafify (topology X) A]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseLeftKanExtension F]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F] :
    (idIso_extensionByZero_comp_restrictionSheaf j A).hom =
      (extensionByZero_adjunction j A).unit :=
  rfl

/-- The inverse of the unit is obtained by adjunction from the inverse of the
right Kan extension counit, followed by that counit. -/
@[simp]
theorem idIso_extensionByZero_comp_restrictionSheaf_inv_app
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify (topology U) A] [HasWeakSheafify (topology X) A]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseLeftKanExtension F]
    [∀ F : U.ProEtᵒᵖ ⥤ A, (restriction j).op.HasPointwiseRightKanExtension F]
    (F : Sheaf (topology U) A) :
    (idIso_extensionByZero_comp_restrictionSheaf j A).inv.app F =
      (restrictionSheaf j A).map
        (((extensionByZero_adjunction j A).homEquiv F ((directImage j A).obj F)).symm
          ((directImage_comp_restrictionSheaf_isoId j A).inv.app F)) ≫
        (directImage_comp_restrictionSheaf_isoId j A).hom.app F :=
  rfl

end ProEt

end AlgebraicGeometry.Scheme
