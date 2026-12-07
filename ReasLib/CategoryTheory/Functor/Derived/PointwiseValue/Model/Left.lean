module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Left-Derived Models and Pointwise Values

This file compares an arbitrary left-derived model with the concrete pointwise limit value.
The chosen total left-derived functor is only one specialization of this construction.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The canonical comparison from any left-derived model to the pointwise limit value. -/
@[stacks 05SA "left-derived model comparison with pointwise values"]
noncomputable def LeftDerived.Value.modelIso
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : C) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    LF.obj (S.Q.obj X) ≅ LeftDerived.Value.obj F S X :=
  ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
      (F' := LF) (F := F) (L := S.Q) (α := α) (W := S)) (S.Q.obj X)).isoLimit

namespace LeftDerived.Value.modelIso

/-- At a localized object, a left-derived model is canonically compared with the pointwise
value at the selected source preimage. -/
@[stacks 05SA "left-derived model comparison at a localization object"]
noncomputable def objPreimage
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : S.Localization) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    LF.obj X ≅ LeftDerived.Value.obj F S (S.Q.objPreimage X) :=
  LF.mapIso (S.Q.objObjPreimageIso X).symm ≪≫
    LeftDerived.Value.modelIso F S LF α (S.Q.objPreimage X)

namespace objPreimage

/-- The forward arbitrary-object comparison first moves to the selected source preimage. -/
@[simp, stacks 05SA]
theorem hom
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : S.Localization) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    (LeftDerived.Value.modelIso.objPreimage F S LF α X).hom =
      LF.map (S.Q.objObjPreimageIso X).inv ≫
        (LeftDerived.Value.modelIso F S LF α (S.Q.objPreimage X)).hom := rfl

/-- The inverse arbitrary-object comparison returns from the selected source preimage. -/
@[simp, stacks 05SA]
theorem inv
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) (X : S.Localization) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] :
    (LeftDerived.Value.modelIso.objPreimage F S LF α X).inv =
      (LeftDerived.Value.modelIso F S LF α (S.Q.objPreimage X)).inv ≫
        LF.map (S.Q.objObjPreimageIso X).hom := rfl

end objPreimage

/-- The model comparison is computed on every projection of the defining limit diagram. -/
@[reassoc (attr := simp), stacks 05SA]
theorem π
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S]
    (X : C) (U : StructuredArrow (S.Q.obj X) S.Q) :
    (LeftDerived.Value.modelIso F S LF α X).hom ≫
        limit.π (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F) U =
      LF.map U.hom ≫ α.app U.right :=
  RightExtension.IsPointwiseRightKanExtensionAt.isoLimit_hom_π
    (Functor.isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
      (F' := LF) (F := F) (L := S.Q) (α := α) (W := S) (S.Q.obj X)) U

set_option backward.isDefEq.respectTransparency false in
/-- Forward naturality of the comparison between a left-derived model and pointwise values. -/
@[reassoc (attr := simp), stacks 05SA]
theorem hom_naturality
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] {X Y : C} (f : X ⟶ Y) :
    LF.map (S.Q.map f) ≫ (LeftDerived.Value.modelIso F S LF α Y).hom =
      (LeftDerived.Value.modelIso F S LF α X).hom ≫
        LeftDerived.Value.map F S f := by
  apply LeftDerived.Value.hom_ext F S
  intro U
  rw [Category.assoc, π, Category.assoc, LeftDerived.Value.map_π, π]
  change LF.map (S.Q.map f) ≫ LF.map U.hom ≫ α.app U.right =
    LF.map (S.Q.map f ≫ U.hom) ≫ α.app U.right
  rw [LF.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse naturality of the comparison between a left-derived model and pointwise values. -/
@[reassoc (attr := simp), stacks 05SA]
theorem inv_naturality
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S] {X Y : C} (f : X ⟶ Y) :
    LeftDerived.Value.map F S f ≫
        (LeftDerived.Value.modelIso F S LF α Y).inv =
      (LeftDerived.Value.modelIso F S LF α X).inv ≫ LF.map (S.Q.map f) := by
  apply (cancel_mono (LeftDerived.Value.modelIso F S LF α Y).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hom_naturality]
  simp only [Iso.inv_hom_id_assoc]

/-- The model comparison identifies every denominator projection with the corresponding
localized map followed by the model counit. -/
@[reassoc (attr := simp), stacks 05SA]
theorem π_denominator
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α S]
    [F.HasPointwiseLeftDerivedFunctor S]
    {X X' : C} (s : X' ⟶ X) (hs : S s) :
    (LeftDerived.Value.modelIso F S LF α X).hom ≫
        LeftDerived.Value.π F S s hs =
      LF.map (Localization.isoOfHom S.Q S s hs).inv ≫ α.app X' :=
  π F S LF α X (StructuredArrow.mk (Localization.isoOfHom S.Q S s hs).inv)

/-- For the identity denominator, the canonical pointwise projection is the model counit. -/
@[reassoc (attr := simp), stacks 05SA]
theorem counit
    (F : C ⥤ D) (S : MorphismProperty C) (LF : S.Localization ⥤ D)
    (α : S.Q ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α S] [S.ContainsIdentities]
    [F.HasPointwiseLeftDerivedFunctor S] (X : C) :
    (LeftDerived.Value.modelIso F S LF α X).hom ≫
        LeftDerived.Value.π F S (𝟙 X) (S.id_mem X) = α.app X := by
  simpa using π_denominator F S LF α (𝟙 X) (S.id_mem X)

set_option backward.isDefEq.respectTransparency false in
/-- A specified localized morphism is invertible after a functor precisely when the canonical
pointwise value map is. The comparison uses the supplied counit and localization uniqueness. -/
theorem isIso_map_iff_of_isLocalization
    {E B : Type*} [Category* E] [Category* B]
    (F : C ⥤ D) (S : MorphismProperty C)
    (L : C ⥤ E) [L.IsLocalization S]
    (LF : E ⥤ D) (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α S] [F.HasPointwiseLeftDerivedFunctor S]
    (H : D ⥤ B) {X Y : C} (f : X ⟶ Y) :
    IsIso (H.map (LF.map (L.map f))) ↔ IsIso (H.map (LeftDerived.Value.map F S f)) := by
  let e := Localization.compUniqFunctor S.Q L S
  let G := (Localization.uniq S.Q L S).functor
  let β : S.Q ⋙ (G ⋙ LF) ⟶ F :=
    (Functor.associator S.Q G LF).inv ≫ Functor.whiskerRight e.hom LF ≫ α
  letI : LF.IsRightKanExtension α := Functor.IsLeftDerivedFunctor.isRightKanExtension LF α S
  letI : (G ⋙ LF).IsRightKanExtension β :=
    (Functor.isRightKanExtension_iff_postcomp₁ G e α).mp inferInstance
  letI : (G ⋙ LF).IsLeftDerivedFunctor β S :=
    (Functor.isLeftDerivedFunctor_iff_isRightKanExtension (G ⋙ LF) β S).mpr inferInstance
  let eX : LF.obj (L.obj X) ≅ LeftDerived.Value.obj F S X :=
    (LF.mapIso (e.app X)).symm ≪≫ LeftDerived.Value.modelIso F S (G ⋙ LF) β X
  let eY : LF.obj (L.obj Y) ≅ LeftDerived.Value.obj F S Y :=
    (LF.mapIso (e.app Y)).symm ≪≫ LeftDerived.Value.modelIso F S (G ⋙ LF) β Y
  have hn : LF.map (L.map f) ≫ eY.hom = eX.hom ≫ LeftDerived.Value.map F S f := by
    change LF.map (L.map f) ≫
        (LF.map (e.inv.app Y) ≫ (LeftDerived.Value.modelIso F S (G ⋙ LF) β Y).hom) =
      (LF.map (e.inv.app X) ≫ (LeftDerived.Value.modelIso F S (G ⋙ LF) β X).hom) ≫
        LeftDerived.Value.map F S f
    rw [← Category.assoc, ← LF.map_comp, e.inv.naturality, LF.map_comp, Category.assoc]
    simpa only [Functor.comp_map, Category.assoc] using
      congrArg (fun g ↦ LF.map (e.inv.app X) ≫ g)
        (hom_naturality F S (G ⋙ LF) β f)
  have hnH : H.map (LF.map (L.map f)) ≫ H.map eY.hom =
      H.map eX.hom ≫ H.map (LeftDerived.Value.map F S f) := by
    simpa only [Functor.map_comp] using congrArg H.map hn
  constructor
  · intro h
    letI := h
    haveI : IsIso (H.map eX.hom ≫ H.map (LeftDerived.Value.map F S f)) := by
      rw [← hnH]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map eX.hom) _
  · intro h
    letI := h
    haveI : IsIso (H.map (LF.map (L.map f)) ≫ H.map eY.hom) := by
      rw [hnH]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (H.map eY.hom)

end LeftDerived.Value.modelIso



end CategoryTheory.Functor
