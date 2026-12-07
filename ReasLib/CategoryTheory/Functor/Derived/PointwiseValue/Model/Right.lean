module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Denominator
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Right-Derived Models and Pointwise Values

This file compares an arbitrary right-derived model with the concrete pointwise colimit value.
The chosen total right-derived functor is only one specialization of this construction.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison from any right-derived model to the pointwise colimit value. -/
@[stacks 05SA "right-derived model comparison with pointwise values"]
noncomputable def RightDerived.Value.modelIso
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : C) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    RF.obj (S.Q.obj X) ≅ RightDerived.Value.obj F S X :=
  ((isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
      (F' := RF) (F := F) (L := S.Q) (α := α) (W := S)) (S.Q.obj X)).isoColimit

namespace RightDerived.Value.modelIso

/-- At a localized object, a right-derived model is canonically compared with the pointwise
value at the selected source preimage. -/
@[stacks 05SA "right-derived model comparison at a localization object"]
noncomputable def objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : S.Localization) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    RF.obj X ≅ RightDerived.Value.obj F S (S.Q.objPreimage X) :=
  RF.mapIso (S.Q.objObjPreimageIso X).symm ≪≫
    RightDerived.Value.modelIso F S RF α (S.Q.objPreimage X)

namespace objPreimage

/-- The forward arbitrary-object comparison first moves to the selected source preimage. -/
@[simp, stacks 05SA]
theorem hom
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : S.Localization) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    (RightDerived.Value.modelIso.objPreimage F S RF α X).hom =
      RF.map (S.Q.objObjPreimageIso X).inv ≫
        (RightDerived.Value.modelIso F S RF α (S.Q.objPreimage X)).hom := rfl

/-- The inverse arbitrary-object comparison returns from the selected source preimage. -/
@[simp, stacks 05SA]
theorem inv
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) (X : S.Localization) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] :
    (RightDerived.Value.modelIso.objPreimage F S RF α X).inv =
      (RightDerived.Value.modelIso F S RF α (S.Q.objPreimage X)).inv ≫
        RF.map (S.Q.objObjPreimageIso X).hom := rfl

end objPreimage

/-- Forward naturality of the comparison between a right-derived model and pointwise values. -/
@[reassoc (attr := simp), stacks 05SA]
theorem hom_naturality
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] {X Y : C} (f : X ⟶ Y) :
    RF.map (S.Q.map f) ≫ (RightDerived.Value.modelIso F S RF α Y).hom =
      (RightDerived.Value.modelIso F S RF α X).hom ≫
        RightDerived.Value.map F S f := sorry

/-- Inverse naturality of the comparison between a right-derived model and pointwise values. -/
@[reassoc (attr := simp), stacks 05SA]
theorem inv_naturality
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S] {X Y : C} (f : X ⟶ Y) :
    RightDerived.Value.map F S f ≫
        (RightDerived.Value.modelIso F S RF α Y).inv =
      (RightDerived.Value.modelIso F S RF α X).inv ≫ RF.map (S.Q.map f) := sorry

/-- The model comparison is computed on every leg of the defining colimit diagram. -/
@[reassoc (attr := simp), stacks 05SA]
theorem ι
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S]
    (X : C) (U : CostructuredArrow S.Q (S.Q.obj X)) :
    α.app U.left ≫ RF.map U.hom ≫
        (RightDerived.Value.modelIso F S RF α X).hom =
      colimit.ι (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F) U :=
  Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_hom
    (Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
      (F' := RF) (F := F) (L := S.Q) (α := α) (W := S) (S.Q.obj X)) U

/-- The model comparison identifies every denominator leg with the corresponding colimit leg. -/
@[reassoc (attr := simp), stacks 05SA]
theorem ι_denominator
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) [RF.IsRightDerivedFunctor α S]
    [F.HasPointwiseRightDerivedFunctor S]
    {X X' : C} (s : X ⟶ X') (hs : S s) :
    α.app X' ≫ RF.map (Localization.isoOfHom S.Q S s hs).inv ≫
        (RightDerived.Value.modelIso F S RF α X).hom =
      RightDerived.Value.ι F S s hs :=
  ι F S RF α X (CostructuredArrow.mk (Localization.isoOfHom S.Q S s hs).inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For the identity denominator, the model unit is the canonical pointwise colimit leg. -/
@[reassoc (attr := simp), stacks 05SA]
theorem unit
    (F : C ⥤ D) (S : MorphismProperty C) (RF : S.Localization ⥤ D)
    (α : F ⟶ S.Q ⋙ RF) [RF.IsRightDerivedFunctor α S] [S.ContainsIdentities]
    [F.HasPointwiseRightDerivedFunctor S] (X : C) :
    α.app X ≫ (RightDerived.Value.modelIso F S RF α X).hom =
      RightDerived.Value.ι F S (𝟙 X) (S.id_mem X) := by
  simpa [Category.id_comp, Category.comp_id] using ι_denominator F S RF α (𝟙 X) (S.id_mem X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An essentially constant derived presentation identifies the specified unit after
postcomposition whenever the maps from the source become invertible on cofinal refinements.
The hypothesis concerns the actual denominator maps, not isomorphisms between their endpoints. -/
theorem isIso_map_unit_of_refinements
    {B : Type*} [Category* B]
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasLeftCalculusOfFractions]
    (RF : S.Localization ⥤ D) (α : F ⟶ S.Q ⋙ RF)
    [RF.IsRightDerivedFunctor α S] [F.HasPointwiseRightDerivedFunctor S]
    (H : D ⥤ B) (X : C) [RightDerived.DefinedAt F S X]
    (hRef : ∀ U : MorphismProperty.Under S ⊤ X,
      ∃ (V : MorphismProperty.Under S ⊤ X) (_ : U ⟶ V),
        IsIso ((F ⋙ H).map V.hom)) :
    IsIso (H.map (α.app X)) := by
  let T := MorphismProperty.Under.toCostructuredArrow S X
  let c : Cocone (RightDerived.Denominator.diagram F S X) :=
    ((Functor.LeftExtension.mk RF α).coconeAt (S.Q.obj X)).whisker T
  have hcol : IsColimit c :=
    (Functor.Final.isColimitWhiskerEquiv T _).symm
      (Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
        (F' := RF) (F := F) (L := S.Q) (α := α) (W := S) (S.Q.obj X))
  obtain ⟨c', hc'⟩ := RightDerived.DefinedAt.denominator_isEssentiallyConstant F S X
  have hc : c.IsEssentiallyConstant := hc'.ofIso (hc'.isColimit.uniqueUpToIso hcol)
  let d : Cocone (RightDerived.Denominator.diagram F S X ⋙ H) := H.mapCocone c
  obtain ⟨i, σ, hσ⟩ := hc.map H
  let U₀ : MorphismProperty.Under S ⊤ X :=
    MorphismProperty.Under.mk ⊤ (𝟙 X) (S.id_mem X)
  obtain ⟨k, ik, jk, hk⟩ := hσ U₀
  obtain ⟨V, t, hV⟩ := hRef k
  letI := hV
  let a := (F ⋙ H).map V.hom
  have hright : (jk ≫ t).right = V.hom := by
    have h := MorphismProperty.Under.w (jk ≫ t)
    change 𝟙 X ≫ (jk ≫ t).right = V.hom at h
    rw [Category.id_comp] at h
    exact h
  have ha : (RightDerived.Denominator.diagram F S X ⋙ H).map (jk ≫ t) = a := by
    change (F ⋙ H).map (jk ≫ t).right = a
    rw [hright]
  have hfactor : a = d.ι.app U₀ ≫ σ.section_ ≫
      (RightDerived.Denominator.diagram F S X ⋙ H).map (ik ≫ t) := by
    rw [← ha, Functor.map_comp, hk]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have hleg : a ≫ d.ι.app V = d.ι.app U₀ := by
    rw [← ha]
    exact d.w (jk ≫ t)
  have hunit : d.ι.app U₀ = H.map (α.app X) := by
    change H.map (α.app X ≫ RF.map
      (Localization.isoOfHom S.Q S (𝟙 X) (S.id_mem X)).inv) = H.map (α.app X)
    simp [Category.comp_id]
  have hIso : IsIso (d.ι.app U₀) := by
    refine ⟨⟨σ.section_ ≫
      (RightDerived.Denominator.diagram F S X ⋙ H).map (ik ≫ t) ≫
        CategoryTheory.inv a, ?_, ?_⟩⟩
    · calc
        d.ι.app U₀ ≫ (σ.section_ ≫
            (RightDerived.Denominator.diagram F S X ⋙ H).map (ik ≫ t) ≫
              CategoryTheory.inv a) = a ≫ CategoryTheory.inv a := by
          simpa only [Category.assoc] using
            congrArg (fun b ↦ b ≫ CategoryTheory.inv a) hfactor.symm
        _ = 𝟙 _ := IsIso.hom_inv_id a
    · calc
        (σ.section_ ≫ (RightDerived.Denominator.diagram F S X ⋙ H).map (ik ≫ t) ≫
            CategoryTheory.inv a) ≫ d.ι.app U₀ =
          σ.section_ ≫ (RightDerived.Denominator.diagram F S X ⋙ H).map (ik ≫ t) ≫
            d.ι.app V := by
          rw [← hleg]
          simp only [Category.assoc, IsIso.inv_hom_id_assoc]
        _ = σ.section_ ≫ d.ι.app i := by rw [d.w (ik ≫ t)]
        _ = 𝟙 _ := σ.id
  simpa only [hunit] using hIso

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The refinement criterion is independent of the localization model. -/
theorem isIso_map_unit_of_refinements_of_isLocalization
    {B E : Type*} [Category* B] [Category* E]
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasLeftCalculusOfFractions]
    (L : C ⥤ E) [L.IsLocalization S]
    (RF : E ⥤ D) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α S] [F.HasPointwiseRightDerivedFunctor S]
    (H : D ⥤ B) (X : C) [RightDerived.DefinedAt F S X]
    (hRef : ∀ U : MorphismProperty.Under S ⊤ X,
      ∃ (V : MorphismProperty.Under S ⊤ X) (_ : U ⟶ V),
        IsIso ((F ⋙ H).map V.hom)) :
    IsIso (H.map (α.app X)) := by
  let e := Localization.compUniqFunctor S.Q L S
  let G := (Localization.uniq S.Q L S).functor
  let β : F ⟶ S.Q ⋙ (G ⋙ RF) :=
    α ≫ Functor.whiskerRight e.inv RF ≫ (Functor.associator S.Q G RF).hom
  letI : RF.IsLeftKanExtension α :=
    Functor.IsRightDerivedFunctor.isLeftKanExtension RF α S
  letI : (G ⋙ RF).IsLeftKanExtension β :=
    (Functor.isLeftKanExtension_iff_postcomp₁ G e α).mp inferInstance
  letI : (G ⋙ RF).IsRightDerivedFunctor β S :=
    (Functor.isRightDerivedFunctor_iff_isLeftKanExtension (G ⋙ RF) β S).mpr inferInstance
  haveI : IsIso (H.map (β.app X)) :=
    isIso_map_unit_of_refinements F S (G ⋙ RF) β H X hRef
  have heq : H.map (β.app X) = H.map (α.app X) ≫ H.map (RF.map (e.inv.app X)) := by
    simp [β]
    rw [Functor.map_id, Category.comp_id]
  haveI : IsIso (H.map (α.app X) ≫ H.map (RF.map (e.inv.app X))) := by
    rw [← heq]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (α.app X)) (H.map (RF.map (e.inv.app X)))

end RightDerived.Value.modelIso



end CategoryTheory.Functor
