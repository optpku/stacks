module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Shift.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Shift.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Construction
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangulated Total Derived Functors

When a triangulated functor has a source-defined derived value at every object, its pointwise
values assemble into the canonical total derived functor. This leaf equips that total functor
with the shift and distinguished-triangle API expected by triangulated applications.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Limits MorphismProperty Pretriangulated

variable {D : Type u₁} {D' : Type u₂} {E : Type u₃}
  [Category.{v₁} D] [Category.{v₂} D'] [Category.{v₃} E]
  (F : D ⥤ D') (S : MorphismProperty D) (L : D ⥤ E)

section Right

variable [HasShift D ℤ] [HasShift D' ℤ] [HasShift E ℤ]

/-- The extension unit exhibiting the source-shifted total right-derived functor as the
right-derived model of `shiftFunctor D n ⋙ F`. -/
@[stacks 05SE "total right-derived source-shift unit"]
noncomputable def totalRightDerivedShiftUnit (n : ℤ)
    [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    shiftFunctor D n ⋙ F ⟶
      L ⋙ (shiftFunctor E n ⋙ F.totalRightDerived L S) :=
  (whiskerLeft (shiftFunctor D n) (F.totalRightDerivedUnit L S) ≫
    (associator _ _ _).inv) ≫
    whiskerRight (L.commShiftIso n).hom (F.totalRightDerived L S) ≫
    (associator _ _ _).hom

omit [HasShift D' ℤ] in
/-- Shifting the source of the total right-derived extension preserves its universal
property. -/
theorem totalRightDerivedShiftUnit_isLeftKanExtension (n : ℤ)
    [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    (shiftFunctor E n ⋙ F.totalRightDerived L S).IsLeftKanExtension
      (totalRightDerivedShiftUnit F S L n) :=
  ((isLeftKanExtension_iff_postcomp₁
          (shiftFunctor E n) (L.commShiftIso n).symm
          (whiskerLeft (shiftFunctor D n) (F.totalRightDerivedUnit L S) ≫
            (associator _ _ _).inv)).mp
        ((isLeftKanExtension_iff_precomp
          (F.totalRightDerived L S) (shiftFunctor D n)
          (F.totalRightDerivedUnit L S)).mp
            ((isRightDerivedFunctor_iff_isLeftKanExtension
              (RF := F.totalRightDerived L S)
              (α := F.totalRightDerivedUnit L S) S).mp inferInstance)))

/-- The canonical shift comparison on the total right-derived functor.  Its first factor is
the uniqueness isomorphism for the source-shifted pointwise Kan extension; its second factor
identifies postcomposition by a shift with the Kan extension of the shifted target functor. -/
@[stacks 05SE "total right-derived shift comparison"]
noncomputable def totalRightDerivedShiftIso (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    shiftFunctor E n ⋙ F.totalRightDerived L S ≅
      F.totalRightDerived L S ⋙ shiftFunctor D' n :=
  (@leftKanExtensionUniqueOfIso _ _ _ _ _ _
      (shiftFunctor E n ⋙ F.totalRightDerived L S)
      (L := L) (F := shiftFunctor D n ⋙ F)
      (totalRightDerivedShiftUnit F S L n)
      (totalRightDerivedShiftUnit_isLeftKanExtension F S L n)
      (G := F ⋙ shiftFunctor D' n) (F.commShiftIso n)
      (F.totalRightDerived L S ⋙ shiftFunctor D' n)
      (whiskerRight (F.totalRightDerivedUnit L S) (shiftFunctor D' n) ≫
        (associator _ _ _).hom)
      (LeftExtension.isPointwiseLeftKanExtensionEquivOfIso
        (LeftExtension.postcompose₂ObjMkIso (shiftFunctor D' n)
          (F.totalRightDerivedUnit L S))
        ((isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
          (F' := F.totalRightDerived L S) (F := F) (L := L)
          (α := F.totalRightDerivedUnit L S) (W := S)).postcompose
            (shiftFunctor D' n))).isLeftKanExtension)

/-- The canonical shift comparison is the unique comparison compatible with the
extension unit. -/
@[reassoc]
theorem totalRightDerivedShiftIso_hom_fac (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    totalRightDerivedShiftUnit F S L n ≫
        whiskerLeft L (totalRightDerivedShiftIso F S L n).hom =
      (F.commShiftIso n).hom ≫
        whiskerRight (F.totalRightDerivedUnit L S) (shiftFunctor D' n) ≫
          (associator _ _ _).hom := by
  letI := totalRightDerivedShiftUnit_isLeftKanExtension F S L n
  exact descOfIsLeftKanExtension_fac _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise compatibility of the canonical shift comparison with the unit. -/
@[reassoc]
theorem totalRightDerivedShiftIso_hom_fac_app (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] (X : D) :
    (F.totalRightDerivedUnit L S).app (X⟦n⟧) ≫
        (F.totalRightDerived L S).map ((L.commShiftIso n).hom.app X) ≫
          (totalRightDerivedShiftIso F S L n).hom.app (L.obj X) =
      (F.commShiftIso n).hom.app X ≫
        (shiftFunctor D' n).map ((F.totalRightDerivedUnit L S).app X) := by
  simpa only [totalRightDerivedShiftUnit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using
    NatTrans.congr_app (totalRightDerivedShiftIso_hom_fac F S L n) X

set_option backward.isDefEq.respectTransparency false in
/-- The canonical total right-derived shift comparison agrees with the zero-shift
comparison. -/
@[stacks 05SE "total right-derived zero-shift coherence"]
theorem totalRightDerivedShiftIso_zero
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    totalRightDerivedShiftIso F S L 0 =
      Functor.CommShift.isoZero (F.totalRightDerived L S) ℤ := by
  letI := totalRightDerivedShiftUnit_isLeftKanExtension F S L 0
  apply Iso.ext
  apply hom_ext_of_isLeftKanExtension _ (totalRightDerivedShiftUnit F S L 0)
  erw [totalRightDerivedShiftIso_hom_fac]
  ext X
  simp only [totalRightDerivedShiftUnit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  simp only [F.commShiftIso_zero, L.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app, map_comp, Category.assoc]
  erw [← (F.totalRightDerived L S).map_comp_assoc
    ((shiftFunctorZero E ℤ).inv.app (L.obj X))
    ((shiftFunctorZero E ℤ).hom.app (L.obj X)), Iso.inv_hom_id_app, map_id, Category.id_comp]
  erw [← (F.totalRightDerivedUnit L S).naturality_assoc
    ((shiftFunctorZero D ℤ).hom.app X)]
  erw [← (shiftFunctorZero D' ℤ).inv.naturality
    ((F.totalRightDerivedUnit L S).app X)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical total right-derived shift comparison is coherent with addition of
integer shifts. -/
@[stacks 05SE "total right-derived additive-shift coherence"]
theorem totalRightDerivedShiftIso_add
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] (a b : ℤ) :
    totalRightDerivedShiftIso F S L (a + b) =
      Functor.CommShift.isoAdd (totalRightDerivedShiftIso F S L a)
        (totalRightDerivedShiftIso F S L b) := by
  letI := totalRightDerivedShiftUnit_isLeftKanExtension F S L (a + b)
  apply Iso.ext
  apply hom_ext_of_isLeftKanExtension _ (totalRightDerivedShiftUnit F S L (a + b))
  erw [totalRightDerivedShiftIso_hom_fac]
  ext X
  simp only [totalRightDerivedShiftUnit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  change (F.commShiftIso (a + b)).hom.app X ≫
      (shiftFunctor D' (a + b)).map ((F.totalRightDerivedUnit L S).app X) =
    (F.totalRightDerivedUnit L S).app (X⟦a + b⟧) ≫
      (F.totalRightDerived L S).map ((L.commShiftIso (a + b)).hom.app X) ≫
        (Functor.CommShift.isoAdd (totalRightDerivedShiftIso F S L a)
          (totalRightDerivedShiftIso F S L b)).hom.app (L.obj X)
  simp only [L.commShiftIso_add, Functor.CommShift.isoAdd_hom_app, map_comp,
    Category.assoc]
  erw [← (F.totalRightDerived L S).map_comp_assoc
    ((shiftFunctorAdd E a b).inv.app (L.obj X))
    ((shiftFunctorAdd E a b).hom.app (L.obj X)), Iso.inv_hom_id_app,
    map_id, Category.id_comp]
  erw [← (F.totalRightDerivedUnit L S).naturality_assoc
    ((shiftFunctorAdd D a b).hom.app X)]
  erw [(totalRightDerivedShiftIso F S L b).hom.naturality_assoc
    ((L.commShiftIso a).hom.app X)]
  erw [totalRightDerivedShiftIso_hom_fac_app_assoc]
  erw [← (shiftFunctor D' b).map_comp_assoc, ← (shiftFunctor D' b).map_comp_assoc,
    Category.assoc, totalRightDerivedShiftIso_hom_fac_app]
  simp only [F.commShiftIso_add, Functor.CommShift.isoAdd_hom_app, map_comp,
    Category.assoc]
  erw [← (shiftFunctorAdd D' a b).inv.naturality
    ((F.totalRightDerivedUnit L S).app X)]
  rfl

/-- Relative to any shift-compatible localization model, a pointwise
total right-derived functor commutes with integer shifts. -/
@[stacks 05SE "total right-derived shift"]
noncomputable instance totalRightDerived_commShift
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseRightDerivedFunctor S] :
    (F.totalRightDerived L S).CommShift ℤ where
  commShiftIso n := totalRightDerivedShiftIso F S L n
  commShiftIso_zero := totalRightDerivedShiftIso_zero F S L
  commShiftIso_add := totalRightDerivedShiftIso_add F S L

/-- Relative to any triangulated localization model, an everywhere
source-defined total right-derived functor is triangulated. -/
@[stacks 05SE "total right-derived exactness", stacks 09LK]
instance totalRightDerived_isTriangulated
    [HasZeroObject D] [HasZeroObject D'] [HasZeroObject E]
    [Preadditive D] [Preadditive D'] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated D] [Pretriangulated D'] [Pretriangulated E]
    [_root_.CategoryTheory.IsTriangulated D]
    [_root_.CategoryTheory.IsTriangulated D']
    [_root_.CategoryTheory.IsTriangulated E]
    [F.CommShift ℤ] [F.IsTriangulated]
    [L.IsLocalization S] [L.CommShift ℤ] [L.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [Functor.RightDerived.EverywhereDefined F S] :
    (F.totalRightDerived L S).IsTriangulated := sorry

end Right

section Left

variable [HasShift D ℤ] [HasShift D' ℤ] [HasShift E ℤ]

/-- The extension counit exhibiting the source-shifted total left-derived functor as the
left-derived model of `shiftFunctor D n ⋙ F`. -/
@[stacks 05SE "total left-derived source-shift counit"]
noncomputable def totalLeftDerivedShiftCounit (n : ℤ)
    [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    L ⋙ (shiftFunctor E n ⋙ F.totalLeftDerived L S) ⟶
      shiftFunctor D n ⋙ F :=
  (associator _ _ _).inv ≫
    whiskerRight (L.commShiftIso n).inv (F.totalLeftDerived L S) ≫
    ((associator _ _ _).hom ≫
      whiskerLeft (shiftFunctor D n) (F.totalLeftDerivedCounit L S))

/-- The canonical shift comparison on the total left-derived functor.  It compares the
source-shifted pointwise Kan extension with the target-shifted one through
`F.commShiftIso`. -/
@[stacks 05SE "total left-derived shift comparison"]
noncomputable def totalLeftDerivedShiftIso (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    shiftFunctor E n ⋙ F.totalLeftDerived L S ≅
      F.totalLeftDerived L S ⋙ shiftFunctor D' n :=
  @rightKanExtensionUniqueOfIso _ _ _ _ _ _
      (shiftFunctor E n ⋙ F.totalLeftDerived L S)
      (L := L) (F := shiftFunctor D n ⋙ F)
      (totalLeftDerivedShiftCounit F S L n)
      (((isRightKanExtension_iff_postcomp₁
          (shiftFunctor E n) (L.commShiftIso n).symm
          ((associator _ _ _).hom ≫
            whiskerLeft (shiftFunctor D n) (F.totalLeftDerivedCounit L S))).mp
        ((isRightKanExtension_iff_precomp
          (F.totalLeftDerived L S) (shiftFunctor D n)
          (F.totalLeftDerivedCounit L S)).mp
            ((isLeftDerivedFunctor_iff_isRightKanExtension
              (LF := F.totalLeftDerived L S)
              (α := F.totalLeftDerivedCounit L S) S).mp inferInstance))))
      (G := F ⋙ shiftFunctor D' n) (F.commShiftIso n)
      (F.totalLeftDerived L S ⋙ shiftFunctor D' n)
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n))
      (RightExtension.isPointwiseRightKanExtensionEquivOfIso
        (RightExtension.postcompose₂ObjMkIso (shiftFunctor D' n)
          (F.totalLeftDerivedCounit L S))
        ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
          (F' := F.totalLeftDerived L S) (F := F) (L := L)
          (α := F.totalLeftDerivedCounit L S) (W := S)).postcompose
            (shiftFunctor D' n))).isRightKanExtension

/-- The canonical left-derived shift comparison is compatible with the counit.
This is the defining right-Kan-extension equation for the comparison isomorphism. -/
@[reassoc]
theorem totalLeftDerivedShiftIso_hom_fac (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    totalLeftDerivedShiftCounit F S L n ≫ (F.commShiftIso n).hom =
      whiskerLeft L (totalLeftDerivedShiftIso F S L n).hom ≫
        ((associator _ _ _).inv ≫
          whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n)) := by
  letI : (F.totalLeftDerived L S ⋙ shiftFunctor D' n).IsRightKanExtension
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n)) :=
    (RightExtension.isPointwiseRightKanExtensionEquivOfIso
      (RightExtension.postcompose₂ObjMkIso (shiftFunctor D' n)
        (F.totalLeftDerivedCounit L S))
      ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
        (F' := F.totalLeftDerived L S) (F := F) (L := L)
        (α := F.totalLeftDerivedCounit L S) (W := S)).postcompose
          (shiftFunctor D' n))).isRightKanExtension
  change totalLeftDerivedShiftCounit F S L n ≫ (F.commShiftIso n).hom =
    whiskerLeft L
      (liftOfIsRightKanExtension
        (F.totalLeftDerived L S ⋙ shiftFunctor D' n)
        ((associator _ _ _).inv ≫
          whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n))
        (shiftFunctor E n ⋙ F.totalLeftDerived L S)
        (totalLeftDerivedShiftCounit F S L n ≫ (F.commShiftIso n).hom)) ≫
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n))
  exact (liftOfIsRightKanExtension_fac
      (F.totalLeftDerived L S ⋙ shiftFunctor D' n)
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' n))
      (shiftFunctor E n ⋙ F.totalLeftDerived L S)
      (totalLeftDerivedShiftCounit F S L n ≫ (F.commShiftIso n).hom)).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem totalLeftDerivedShiftIso_hom_fac_app (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] (X : D) :
    (totalLeftDerivedShiftCounit F S L n).app X ≫
        (F.commShiftIso n).hom.app X =
      (totalLeftDerivedShiftIso F S L n).hom.app (L.obj X) ≫
        (F.totalLeftDerivedCounit L S).app X⟦n⟧' := by
  simpa only [totalLeftDerivedShiftCounit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using
    NatTrans.congr_app (totalLeftDerivedShiftIso_hom_fac F S L n) X

set_option backward.isDefEq.respectTransparency false in
/-- Counit compatibility after transporting the source shift along the localization. -/
@[reassoc]
theorem totalLeftDerivedShiftIso_hom_counit_app (n : ℤ)
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] (X : D) :
    (F.totalLeftDerived L S).map ((L.commShiftIso n).hom.app X) ≫
        (totalLeftDerivedShiftIso F S L n).hom.app (L.obj X) ≫
          (shiftFunctor D' n).map ((F.totalLeftDerivedCounit L S).app X) =
      (F.totalLeftDerivedCounit L S).app (X⟦n⟧) ≫
        (F.commShiftIso n).hom.app X := by
  have h := congrArg
    (fun f => (F.totalLeftDerived L S).map ((L.commShiftIso n).hom.app X) ≫ f)
    (totalLeftDerivedShiftIso_hom_fac_app F S L n X)
  simpa only [totalLeftDerivedShiftCounit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc, ← map_comp_assoc,
    Iso.hom_inv_id_app, map_id] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical total left-derived shift comparison agrees with the zero-shift
comparison. -/
@[stacks 05SE "total left-derived zero-shift coherence"]
theorem totalLeftDerivedShiftIso_zero
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    totalLeftDerivedShiftIso F S L 0 =
      Functor.CommShift.isoZero (F.totalLeftDerived L S) ℤ := by
  letI : (F.totalLeftDerived L S ⋙ shiftFunctor D' (0 : ℤ)).IsRightKanExtension
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' (0 : ℤ))) :=
    (RightExtension.isPointwiseRightKanExtensionEquivOfIso
      (RightExtension.postcompose₂ObjMkIso (shiftFunctor D' (0 : ℤ))
        (F.totalLeftDerivedCounit L S))
      ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
        (F' := F.totalLeftDerived L S) (F := F) (L := L)
        (α := F.totalLeftDerivedCounit L S) (W := S)).postcompose
          (shiftFunctor D' (0 : ℤ)))).isRightKanExtension
  apply Iso.ext
  apply hom_ext_of_isRightKanExtension _
    ((associator _ _ _).inv ≫
      whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' (0 : ℤ)))
  rw [← totalLeftDerivedShiftIso_hom_fac]
  ext X
  simp only [totalLeftDerivedShiftCounit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  simp only [F.commShiftIso_zero, L.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app, Functor.CommShift.isoZero_inv_app,
    map_comp, Category.assoc]
  erw [← (F.totalLeftDerivedCounit L S).naturality_assoc
    ((shiftFunctorZero D ℤ).hom.app X)]
  simp only [comp_map]
  erw [← (F.totalLeftDerived L S).map_comp_assoc
    (L.map ((shiftFunctorZero D ℤ).inv.app X))
    (L.map ((shiftFunctorZero D ℤ).hom.app X)),
    ← L.map_comp, Iso.inv_hom_id_app]
  simp only [map_id, Category.id_comp]
  erw [← (shiftFunctorZero D' ℤ).inv.naturality
    ((F.totalLeftDerivedCounit L S).app X)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical total left-derived shift comparison is coherent with addition of integer
shifts. -/
@[stacks 05SE "total left-derived additive-shift coherence"]
theorem totalLeftDerivedShiftIso_add
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] (a b : ℤ) :
    totalLeftDerivedShiftIso F S L (a + b) =
      Functor.CommShift.isoAdd (totalLeftDerivedShiftIso F S L a)
        (totalLeftDerivedShiftIso F S L b) := by
  letI : (F.totalLeftDerived L S ⋙ shiftFunctor D' (a + b)).IsRightKanExtension
      ((associator _ _ _).inv ≫
        whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' (a + b))) :=
    (RightExtension.isPointwiseRightKanExtensionEquivOfIso
      (RightExtension.postcompose₂ObjMkIso (shiftFunctor D' (a + b))
        (F.totalLeftDerivedCounit L S))
      ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
        (F' := F.totalLeftDerived L S) (F := F) (L := L)
        (α := F.totalLeftDerivedCounit L S) (W := S)).postcompose
          (shiftFunctor D' (a + b)))).isRightKanExtension
  apply Iso.ext
  apply hom_ext_of_isRightKanExtension _
    ((associator _ _ _).inv ≫
      whiskerRight (F.totalLeftDerivedCounit L S) (shiftFunctor D' (a + b)))
  ext X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_inv_app, Category.id_comp]
  rw [← cancel_epi ((F.totalLeftDerived L S).map ((L.commShiftIso (a + b)).hom.app X))]
  rw [totalLeftDerivedShiftIso_hom_counit_app]
  simp only [L.commShiftIso_add, Functor.CommShift.isoAdd_hom_app,
    map_comp, Category.assoc]
  erw [← (F.totalLeftDerived L S).map_comp_assoc
    ((shiftFunctorAdd E a b).inv.app (L.obj X))
    ((shiftFunctorAdd E a b).hom.app (L.obj X)), Iso.inv_hom_id_app,
    map_id, Category.id_comp]
  erw [(totalLeftDerivedShiftIso F S L b).hom.naturality_assoc
    ((L.commShiftIso a).hom.app X)]
  erw [← (shiftFunctorAdd D' a b).inv.naturality
    ((F.totalLeftDerivedCounit L S).app X)]
  simp only [comp_map]
  erw [← (shiftFunctor D' b).map_comp_assoc,
    ← (shiftFunctor D' b).map_comp_assoc]
  simp only [Category.assoc]
  erw [totalLeftDerivedShiftIso_hom_counit_app]
  simp only [map_comp, Category.assoc]
  erw [totalLeftDerivedShiftIso_hom_counit_app_assoc]
  erw [(F.totalLeftDerivedCounit L S).naturality_assoc
    ((shiftFunctorAdd D a b).hom.app X)]
  simp only [F.commShiftIso_add, Functor.CommShift.isoAdd_hom_app,
    map_comp, Category.assoc]


/-- Relative to any shift-compatible localization model, a pointwise
total left-derived functor commutes with integer shifts. -/
@[stacks 05SE "total left-derived shift"]
noncomputable instance totalLeftDerived_commShift
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    (F.totalLeftDerived L S).CommShift ℤ where
  commShiftIso n := totalLeftDerivedShiftIso F S L n
  commShiftIso_zero := totalLeftDerivedShiftIso_zero F S L
  commShiftIso_add := totalLeftDerivedShiftIso_add F S L

set_option backward.isDefEq.respectTransparency false in
/-- The specified total left-derived counit commutes with integer shifts for the
canonical right-Kan shift comparison. -/
instance totalLeftDerivedCounit_commShift
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [F.HasPointwiseLeftDerivedFunctor S] :
    NatTrans.CommShift (F.totalLeftDerivedCounit L S) ℤ where
  shift_comm n := by
    ext X
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      commShiftIso_comp_hom_app]
    rw [← cancel_epi ((F.totalLeftDerived L S).map ((L.commShiftIso n).inv.app X))]
    change (F.totalLeftDerived L S).map ((L.commShiftIso n).inv.app X) ≫
        (((F.totalLeftDerived L S).map ((L.commShiftIso n).hom.app X) ≫
          (totalLeftDerivedShiftIso F S L n).hom.app (L.obj X)) ≫
            ((F.totalLeftDerivedCounit L S).app X)⟦n⟧') = _
    simpa only [totalLeftDerivedShiftCounit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
      Category.id_comp, Category.comp_id, Category.assoc, ← map_comp_assoc,
      Iso.inv_hom_id_app, map_id] using
      (totalLeftDerivedShiftIso_hom_fac_app F S L n X).symm


set_option backward.isDefEq.respectTransparency false in
/-- The total-to-pointwise comparison commutes with the canonical integer shift
comparisons. No triangulatedness of the total functor is assumed. -/
@[reassoc]
theorem LeftDerived.Value.totalIso.ofLocalization_shift
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [S.IsCompatibleWithShift ℤ] [S.HasRightCalculusOfFractions]
    [F.HasPointwiseLeftDerivedFunctor S] (X : D) (n : ℤ) :
    (F.totalLeftDerived L S).map ((L.commShiftIso n).hom.app X) ≫
        (totalLeftDerivedShiftIso F S L n).hom.app (L.obj X) ≫
          ((LeftDerived.Value.totalIso.ofLocalization F S L X).hom)⟦n⟧' =
      (LeftDerived.Value.totalIso.ofLocalization F S L (X⟦n⟧)).hom ≫
        (LeftDerived.Value.Shift.valueIso F S X n).hom := by
  apply LeftDerived.Value.shifted_hom_ext_denominator F S X n
  intro X' s hs
  have hL : (L.commShiftIso n).hom.app X ≫
        ((Localization.isoOfHom L S s hs).inv)⟦n⟧' =
      (Localization.isoOfHom L S (s⟦n⟧') (S.shift hs n)).inv ≫
        (L.commShiftIso n).hom.app X' := by
    apply (cancel_epi (Localization.isoOfHom L S (s⟦n⟧') (S.shift hs n)).hom).1
    change L.map (s⟦n⟧') ≫ _ = _
    rw [← Category.assoc, L.commShiftIso_hom_naturality]
    simp only [Category.assoc, ← Functor.map_comp, Localization.isoOfHom_hom_inv_id,
      Functor.map_id, Category.comp_id, Localization.isoOfHom_hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc, ← Functor.map_comp,
    LeftDerived.Value.totalIso.ofLocalization_π_denominator,
    LeftDerived.Value.totalIso.ofLocalization_π_denominator_assoc,
    LeftDerived.Value.Shift.valueIso_hom_comp_projection]
  simp only [Functor.map_comp, Category.assoc]
  erw [← (totalLeftDerivedShiftIso F S L n).hom.naturality_assoc
    (Localization.isoOfHom L S s hs).inv]
  simp only [comp_map, comp_obj]
  erw [← Functor.map_comp_assoc, hL, Functor.map_comp_assoc,
    totalLeftDerivedShiftIso_hom_counit_app]
  rfl



/-- Shift compatibility for the original comparison on the canonical localization. -/
@[reassoc]
theorem LeftDerived.Value.totalIso.shift
    [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ] [S.HasRightCalculusOfFractions]
    [F.HasPointwiseLeftDerivedFunctor S] (X : D) (n : ℤ) :
    (F.totalLeftDerived S.Q S).map ((S.Q.commShiftIso n).hom.app X) ≫
        (totalLeftDerivedShiftIso F S S.Q n).hom.app (S.Q.obj X) ≫
          ((LeftDerived.Value.totalIso F S X).hom)⟦n⟧' =
      (LeftDerived.Value.totalIso F S (X⟦n⟧)).hom ≫
        (LeftDerived.Value.Shift.valueIso F S X n).hom := by
  simpa only [LeftDerived.Value.totalIso.ofLocalization_self] using
    LeftDerived.Value.totalIso.ofLocalization_shift F S S.Q X n

set_option backward.isDefEq.respectTransparency false in
/-- The three canonical total-value comparisons form an isomorphism of triangles,
including the connecting morphism to the shift. -/
noncomputable def LeftDerived.Value.totalIso.triangleIso
    [F.CommShift ℤ] [L.IsLocalization S] [L.CommShift ℤ]
    [S.IsCompatibleWithShift ℤ] [S.HasRightCalculusOfFractions]
    [F.HasPointwiseLeftDerivedFunctor S] (T : Triangle D) :
    (L ⋙ F.totalLeftDerived L S).mapTriangle.obj T ≅
      LeftDerived.Value.triangle F S T :=
  Triangle.isoMk _ _
    (LeftDerived.Value.totalIso.ofLocalization F S L T.obj₁)
    (LeftDerived.Value.totalIso.ofLocalization F S L T.obj₂)
    (LeftDerived.Value.totalIso.ofLocalization F S L T.obj₃)
    (LeftDerived.Value.totalIso.ofLocalization_hom_naturality F S L T.mor₁)
    (LeftDerived.Value.totalIso.ofLocalization_hom_naturality F S L T.mor₂)
    (by
      change ((F.totalLeftDerived L S).map (L.map T.mor₃) ≫
        ((L ⋙ F.totalLeftDerived L S).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ _ = _
      simp only [commShiftIso_comp_hom_app, Category.assoc]
      change (F.totalLeftDerived L S).map (L.map T.mor₃) ≫
        (F.totalLeftDerived L S).map ((L.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
          (totalLeftDerivedShiftIso F S L (1 : ℤ)).hom.app (L.obj T.obj₁) ≫
            ((LeftDerived.Value.totalIso.ofLocalization F S L T.obj₁).hom)⟦(1 : ℤ)⟧' =
        (LeftDerived.Value.totalIso.ofLocalization F S L T.obj₃).hom ≫
          (LeftDerived.Value.map F S T.mor₃ ≫
            (LeftDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom)
      rw [LeftDerived.Value.totalIso.ofLocalization_shift,
        ← Category.assoc, LeftDerived.Value.totalIso.ofLocalization_hom_naturality]
      simp only [Category.assoc])

/-- Relative to any triangulated localization model, an everywhere
source-defined total left-derived functor is triangulated. -/
@[stacks 05SE "total left-derived exactness"]
instance totalLeftDerived_isTriangulated
    [HasZeroObject D] [HasZeroObject D'] [HasZeroObject E]
    [Preadditive D] [Preadditive D'] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated D] [Pretriangulated D'] [Pretriangulated E]
    [_root_.CategoryTheory.IsTriangulated D]
    [_root_.CategoryTheory.IsTriangulated D']
    [_root_.CategoryTheory.IsTriangulated E]
    [F.CommShift ℤ] [F.IsTriangulated]
    [L.IsLocalization S] [L.CommShift ℤ] [L.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [Functor.LeftDerived.EverywhereDefined F S] :
    (F.totalLeftDerived L S).IsTriangulated where
  map_distinguished T hT := by
    letI := Localization.essSurj_mapArrow L S
    obtain ⟨T₀, e, hT₀⟩ := (L.distTriang_iff T).mp hT
    exact isomorphic_distinguished _
      (LeftDerived.DefinedAt.Triangle.valueDistinguished (F := F) (S := S) T₀ hT₀) _
      ((F.totalLeftDerived L S).mapTriangle.mapIso e ≪≫
        (mapTriangleCompIso L (F.totalLeftDerived L S)).symm.app T₀ ≪≫
        LeftDerived.Value.totalIso.triangleIso F S L T₀)

end Left



end CategoryTheory.Functor


namespace CategoryTheory.Functor.Homotopy

open ComplexShape

universe uA vA uB vB wB

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

set_option backward.isDefEq.respectTransparency false in
/-- The cochain comparison preserves the standard shift structures on the
homotopy quotient, termwise application and derived localization. -/
instance cochainIso_hom_commShift (F : A ⥤ B) [F.Additive] :
    NatTrans.CommShift (Functor.Homotopy.cochainIso F).hom ℤ := by
  simp only [Functor.Homotopy.cochainIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  dsimp only [Functor.Homotopy.toDerived]
  infer_instance

end CategoryTheory.Functor.Homotopy

namespace CategoryTheory.Functor.LeftDerived.Homotopy

open ComplexShape

universe uA vA wA uB vB wB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

set_option backward.isDefEq.respectTransparency false in
/-- The cochain counit inherits shift compatibility through the canonical
quotient and cochain comparisons. -/
instance cochainCounit_commShift (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    NatTrans.CommShift (cochainCounit F) ℤ := by
  haveI : NatTrans.CommShift (counit F) ℤ :=
    Functor.totalLeftDerivedCounit_commShift (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
  -- The associator has identity components in both directions.  Use its
  -- forward form here to retain the parenthesized standard shift structures.
  change NatTrans.CommShift
    (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).inv (functor F) ≫
      (Functor.associator (HomotopyCategory.quotient A (up ℤ))
        (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A)
        (functor F)).hom ≫
      Functor.whiskerLeft (HomotopyCategory.quotient A (up ℤ)) (counit F) ≫
      (Functor.Homotopy.cochainIso F).hom) ℤ
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Integer-shift compatibility of the specified cochain counit, with the
standard comparisons for localization and termwise application. -/
@[reassoc]
theorem cochainCounit_shift (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (n : ℤ) (K : CochainComplex A ℤ) :
    (functor F).map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        ((functor F).commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
          ((cochainCounit F).app K)⟦n⟧' =
      (cochainCounit F).app (K⟦n⟧) ≫
        DerivedCategory.Q.map
          (((F.mapHomologicalComplex (up ℤ)).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((F.mapHomologicalComplex (up ℤ)).obj K) := by
  have h := NatTrans.shift_app_comm (cochainCounit F) n K
  simp only [Functor.commShiftIso_comp_hom_app] at h
  exact (Category.assoc _ _ _).symm.trans h

end CategoryTheory.Functor.LeftDerived.Homotopy
