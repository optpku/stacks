module
public import ReasLib.CategoryTheory.Functor.KanExtension.OverIndex
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v u' v' w z
namespace CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false in
/-- The actual Kan/sheafification construction has the expected unit. This
localization-facing form keeps the unit specification independent of coefficient
comparison helpers. -/
theorem sliceConstructionUnit_app_hom
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (A : Type w) [Category.{z} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [F.IsContinuous J K] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P] (P : Sheaf J A) :
    ((sheafPullbackConstruction.sheafAdjunctionContinuous F A J K).unit.app P).hom =
      F.op.leftKanExtensionUnit P.obj ≫
        whiskerLeft F.op (toSheafify K (F.op.leftKanExtension P.obj)) := by
  change (sheafToPresheaf J A).map
    ((sheafPullbackConstruction.sheafAdjunctionContinuous F A J K).unit.app P) = _
  simp only [sheafPullbackConstruction.sheafAdjunctionContinuous,
    Adjunction.map_restrictFullyFaithful_unit_app,
    Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  simp only [Iso.refl_hom, NatTrans.id_app]
  change (F.op.leftKanExtensionUnit P.obj ≫
    whiskerLeft F.op (toSheafify K (F.op.leftKanExtension P.obj))) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasBinaryProducts C] [HasBinaryProducts D]
variable [PreservesLimitsOfShape (Discrete WalkingPair) F]
variable (A : Type w) [Category.{z} A] (V : C)
variable [HasWeakSheafify J A] [HasWeakSheafify K A]
variable [HasWeakSheafify (J.over V) A] [HasWeakSheafify (K.over (F.obj V)) A]
variable [(Over.post F).IsContinuous (J.over V) (K.over (F.obj V))]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseLeftKanExtension P]
variable [∀ P : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasLeftKanExtension P]
variable [∀ P : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasPointwiseLeftKanExtension P]
variable [∀ P : (Over (F.obj V))ᵒᵖ ⥤ A,
    (Over.forget (F.obj V)).op.HasPointwiseRightKanExtension P]

/-- Sheaf inverse image commutes with restriction to a slice through actual Kan maps. -/
def sheafPullbackSliceIso (P : Sheaf J A) :
    ((F.sheafPullback A J K).obj P).over (F.obj V) ≅
      ((Over.post F).sheafPullback A (J.over V) (K.over (F.obj V))).obj (P.over V) := by
  let Q := P.obj
  let e := overKanIso F V Q
  exact ((K.overPullback A (F.obj V)).mapIso
      ((sheafPullbackConstruction.sheafPullbackIso F A J K).app P)) ≪≫
    ((Over.forget (F.obj V)).pushforwardContinuousSheafificationCompatibility
      A (K.over (F.obj V)) K).symm.app (F.op.leftKanExtension Q) ≪≫
    (presheafToSheaf (K.over (F.obj V)) A).mapIso e.symm ≪≫
    ((sheafPullbackConstruction.sheafPullbackIso (Over.post F) A (J.over V) (K.over (F.obj V))).app (P.over V)).symm

/-- Inverse image on the slice retains the same constant coefficient object. -/
def constantSheafPullbackSliceIso (E : A) :
    ((Over.post F).sheafPullback A (J.over V) (K.over (F.obj V))).obj
      ((constantSheaf (J.over V) A).obj E) ≅
        (constantSheaf (K.over (F.obj V)) A).obj E := by
  let ht : IsTerminal (Over.mk (𝟙 V)) := Over.mkIdTerminal
  let ht' : IsTerminal ((Over.post F).obj (Over.mk (𝟙 V))) :=
    IsTerminal.ofIso Over.mkIdTerminal (Over.isoMk (Iso.refl _) (by
      change 𝟙 (F.obj V) ≫ F.map (𝟙 V) = 𝟙 (F.obj V)
      rw [F.map_id, Category.id_comp]))
  exact (((constantSheafAdj (J.over V) A ht).comp
      ((Over.post F).sheafAdjunctionContinuous A (J.over V) (K.over (F.obj V)))).leftAdjointUniq
        (constantSheafAdj (K.over (F.obj V)) A ht')).app E

/-- A supplied constant chart pulls back by the specified slice comparison. -/
def pulledConstantChartIso (P : Sheaf J A) (E : A)
    (e : P.over V ≅ (constantSheaf (J.over V) A).obj E) :
    ((F.sheafPullback A J K).obj P).over (F.obj V) ≅
      (constantSheaf (K.over (F.obj V)) A).obj E :=
  sheafPullbackSliceIso F J K A V P ≪≫
    ((Over.post F).sheafPullback A (J.over V) (K.over (F.obj V))).mapIso e ≪≫
    constantSheafPullbackSliceIso F J K A V E

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (A : Type w) [Category.{z} A]

section Localization

variable (S : C ⥤ D) (U : C) (W : D) (T : Over U ⥤ Over W)
variable [S.IsContinuous J K] [T.IsContinuous (J.over U) (K.over W)]
variable [HasWeakSheafify K A] [HasWeakSheafify (K.over W) A]
variable [∀ P : Cᵒᵖ ⥤ A, S.op.HasLeftKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ A, S.op.HasPointwiseLeftKanExtension P]
variable [∀ P : (Over U)ᵒᵖ ⥤ A, T.op.HasLeftKanExtension P]
variable [∀ P : (Over W)ᵒᵖ ⥤ A, (Over.forget W).op.HasPointwiseRightKanExtension P]
variable (sq : TwoSquare (Over.forget U).op T.op S.op (Over.forget W).op)

omit [∀ P : Cᵒᵖ ⥤ A, S.op.HasPointwiseLeftKanExtension P]
  [∀ P : (Over W)ᵒᵖ ⥤ A, (Over.forget W).op.HasPointwiseRightKanExtension P] in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical Kan base-change map carries the slice unit to the ambient unit. -/
theorem localizationKan_unit_app (P : Sheaf J A) (X : (Over U)ᵒᵖ) :
    (T.op.leftKanExtensionUnit ((Over.forget U).op ⋙ P.obj)).app X ≫
        (sq.lanBaseChange.app P.obj).app (T.op.obj X) =
      (S.op.leftKanExtensionUnit P.obj).app ((Over.forget U).op.obj X) ≫
        (S.op.leftKanExtension P.obj).map (sq.app X) := by
  let ν := ((Functor.LeftExtension.mk _ (S.op.lanUnit.app P.obj)).compTwoSquare sq).hom
  have h : ((T.op.lanAdjunction A).homEquiv _ _)
      (sq.lanBaseChange.app P.obj) = ν :=
    Equiv.apply_symm_apply _ ν
  rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
  have hx := NatTrans.congr_app h X
  change (T.op.leftKanExtensionUnit ((Over.forget U).op ⋙ P.obj)).app X ≫
      (sq.lanBaseChange.app P.obj).app (T.op.obj X) =
    (S.op.leftKanExtensionUnit P.obj).app ((Over.forget U).op.obj X) ≫ 𝟙 _ ≫
      (S.op.leftKanExtension P.obj).map (sq.app X) ≫ 𝟙 _ at hx
  simpa only [Category.id_comp, Category.comp_id] using hx

/-- An exact localization square compares the actual sheaf pullbacks through
the canonical Kan and sheafification maps. -/
def sheafPullbackLocalizationIso [sq.GuitartExact] (P : Sheaf J A) :
    ((S.sheafPullback A J K).obj P).over W ≅
      (T.sheafPullback A (J.over U) (K.over W)).obj (P.over U) :=
  (K.overPullback A W).mapIso
      ((sheafPullbackConstruction.sheafPullbackIso S A J K).app P) ≪≫
    ((Over.forget W).pushforwardContinuousSheafificationCompatibility
      A (K.over W) K).symm.app (S.op.leftKanExtension P.obj) ≪≫
    (presheafToSheaf (K.over W) A).mapIso (asIso (sq.lanBaseChange.app P.obj)).symm ≪≫
    ((sheafPullbackConstruction.sheafPullbackIso T A (J.over U) (K.over W)).app (P.over U)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The reverse localization comparison is the map induced by Kan base change,
followed by the canonical sheafification comparison. -/
theorem sheafPullbackLocalizationIso_inv_fac [sq.GuitartExact] (P : Sheaf J A) :
    (sheafPullbackLocalizationIso J K A S U W T sq P).inv ≫
        (K.overPullback A W).map
          ((sheafPullbackConstruction.sheafPullbackIso S A J K).hom.app P) =
      (sheafPullbackConstruction.sheafPullbackIso T A (J.over U) (K.over W)).hom.app (P.over U) ≫
        (presheafToSheaf (K.over W) A).map (sq.lanBaseChange.app P.obj) ≫
          ((Over.forget W).pushforwardContinuousSheafificationCompatibility
            A (K.over W) K).hom.app (S.op.leftKanExtension P.obj) := by
  simp [sheafPullbackLocalizationIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The localization comparison intertwines the two pullback units on every chart. -/
theorem sheafPullbackLocalizationIso_unit_app [sq.GuitartExact]
    (P : Sheaf J A) (X : (Over U)ᵒᵖ) :
    ((T.sheafAdjunctionContinuous A (J.over U) (K.over W)).unit.app (P.over U)).hom.app X ≫
        (sheafPullbackLocalizationIso J K A S U W T sq P).inv.hom.app (T.op.obj X) =
      ((S.sheafAdjunctionContinuous A J K).unit.app P).hom.app ((Over.forget U).op.obj X) ≫
        ((S.sheafPullback A J K).obj P).obj.map (sq.app X) := by
  let x := (Over.forget U).op.obj X
  let y := T.op.obj X
  let z := (Over.forget W).op.obj y
  let E := (S.sheafPullback A J K).obj P
  let L := S.op.leftKanExtension P.obj
  let L₀ := T.op.leftKanExtension ((Over.forget U).op ⋙ P.obj)
  let k := sq.lanBaseChange.app P.obj
  let iS := sheafPullbackConstruction.sheafPullbackIso S A J K
  let iT := sheafPullbackConstruction.sheafPullbackIso T A (J.over U) (K.over W)
  let c := ((Over.forget W).pushforwardContinuousSheafificationCompatibility
    A (K.over W) K).hom.app L
  let ηS := ((S.sheafAdjunctionContinuous A J K).unit.app P).hom.app x
  let ηT := ((T.sheafAdjunctionContinuous A (J.over U) (K.over W)).unit.app (P.over U)).hom.app X
  have hs := NatTrans.congr_app
    (congrArg (fun f ↦ f.hom)
      (Adjunction.unit_leftAdjointUniq_hom_app
        (S.sheafAdjunctionContinuous A J K)
        (sheafPullbackConstruction.sheafAdjunctionContinuous S A J K) P)) x
  rw [sliceConstructionUnit_app_hom] at hs
  change ηS ≫ (iS.hom.app P).hom.app (S.op.obj x) =
    (S.op.leftKanExtensionUnit P.obj).app x ≫ (toSheafify K L).app (S.op.obj x) at hs
  have ht := NatTrans.congr_app
    (congrArg (fun f ↦ f.hom)
      (Adjunction.unit_leftAdjointUniq_hom_app
        (T.sheafAdjunctionContinuous A (J.over U) (K.over W))
        (sheafPullbackConstruction.sheafAdjunctionContinuous T A (J.over U) (K.over W))
        (P.over U))) X
  rw [sliceConstructionUnit_app_hom] at ht
  change ηT ≫ (iT.hom.app (P.over U)).hom.app y =
    (T.op.leftKanExtensionUnit ((Over.forget U).op ⋙ P.obj)).app X ≫
      (toSheafify (K.over W) L₀).app y at ht
  have hf := congrArg (fun f ↦ f.hom.app y)
    (sheafPullbackLocalizationIso_inv_fac J K A S U W T sq P)
  change (sheafPullbackLocalizationIso J K A S U W T sq P).inv.hom.app y ≫
      (iS.hom.app P).hom.app z =
    (iT.hom.app (P.over U)).hom.app y ≫ (sheafifyMap (K.over W) k).app y ≫ c.hom.app y at hf
  have hk := localizationKan_unit_app (J := J) (A := A) (S := S) (U := U) (W := W) (T := T) sq P X
  have hc := NatTrans.congr_app
    ((Over.forget W).toSheafify_pullbackSheafificationCompatibility A (K.over W) K L) y
  change (toSheafify (K.over W) ((Over.forget W).op ⋙ L)).app y ≫ c.hom.app y =
    (toSheafify K L).app z at hc
  have hτ := NatTrans.congr_app (toSheafify_naturality (K.over W) k) y
  change k.app y ≫ (toSheafify (K.over W) ((Over.forget W).op ⋙ L)).app y =
    (toSheafify (K.over W) L₀).app y ≫ (sheafifyMap (K.over W) k).app y at hτ
  have hn := (toSheafify K L).naturality (sq.app X)
  change L.map (sq.app X) ≫ (toSheafify K L).app z =
    (toSheafify K L).app (S.op.obj x) ≫
      ((presheafToSheaf K A).obj L).obj.map (sq.app X) at hn
  have hi := (iS.hom.app P).hom.naturality (sq.app X)
  change E.obj.map (sq.app X) ≫ (iS.hom.app P).hom.app z =
    (iS.hom.app P).hom.app (S.op.obj x) ≫
      ((presheafToSheaf K A).obj L).obj.map (sq.app X) at hi
  apply (cancel_mono ((iS.hom.app P).hom.app z)).1
  change (ηT ≫ (sheafPullbackLocalizationIso J K A S U W T sq P).inv.hom.app y) ≫
      (iS.hom.app P).hom.app z = (ηS ≫ E.obj.map (sq.app X)) ≫ (iS.hom.app P).hom.app z
  calc
    _ = (ηT ≫ (iT.hom.app (P.over U)).hom.app y) ≫
        (sheafifyMap (K.over W) k).app y ≫ c.hom.app y := by rw [Category.assoc, hf, Category.assoc]
    _ = ((T.op.leftKanExtensionUnit ((Over.forget U).op ⋙ P.obj)).app X ≫
        (toSheafify (K.over W) L₀).app y) ≫
        (sheafifyMap (K.over W) k).app y ≫ c.hom.app y := by rw [ht]
    _ = ((T.op.leftKanExtensionUnit ((Over.forget U).op ⋙ P.obj)).app X ≫ k.app y) ≫
        (toSheafify K L).app z := by
      rw [Category.assoc,
        ← Category.assoc ((toSheafify (K.over W) L₀).app y) ((sheafifyMap (K.over W) k).app y) (c.hom.app y),
        ← hτ, Category.assoc, hc, ← Category.assoc]
    _ = ((S.op.leftKanExtensionUnit P.obj).app x ≫ L.map (sq.app X)) ≫
        (toSheafify K L).app z := by rw [hk]
    _ = ((S.op.leftKanExtensionUnit P.obj).app x ≫ (toSheafify K L).app (S.op.obj x)) ≫
        ((presheafToSheaf K A).obj L).obj.map (sq.app X) := by rw [Category.assoc, hn, Category.assoc]
    _ = (ηS ≫ (iS.hom.app P).hom.app (S.op.obj x)) ≫
        ((presheafToSheaf K A).obj L).obj.map (sq.app X) := by rw [hs]
    _ = _ := by rw [Category.assoc, ← hi, Category.assoc]

end Localization

end CategoryTheory.Functor
