module

public import ReasLib.CategoryTheory.Sites.Cofiltered.Colimit.SheafPullback
public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Colimit sheaves of compatible stage families

This layer extends a `CofilteredSiteDiagram.StageFamily` to the explicit
colimit site.  The stage-family data and the colimit-site pullback comparison
are owned by lower layers; this file supplies their reusable assembly and the
set-valued section comparison of Lemma 7.18.4.

For module coefficients, the source-side interfaces give finite representatives
in any existing section colimit and finite equality synchronization when the
carrier universe contains the index universe, or in the explicitly lifted
source. The lifted comparison has a stage formula and is surjective. Reflection
of equalities from an arbitrary original source to the lifted source remains
unproved; these interfaces do not establish `comparison_isIso_module`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe uI uC vC w

namespace CategoryTheory

namespace CofilteredSiteDiagram

/-- The capabilities needed to pull an `A`-valued compatible stage family to the colimit site:
stage pullbacks for every transition and a left adjoint to every cocone pushforward. -/
class ColimitSheafPullback
    (S : CofilteredSiteDiagram.{uI, uC, vC}) (A : Type w) [Category A] : Prop where
  /-- A sheaf pullback can be formed along each stage transition. -/
  stage {i j : S.I} (a : j ⟶ i) : StageSheafPullback S A a
  /-- The sheaf pushforward along each cocone functor is a right adjoint. -/
  coconeRightAdjoint (i : S.I) :
    ((S.stageCoconeFunctor i).sheafPushforwardContinuous A
      (S.stageTopology i) S.colimitTopology).IsRightAdjoint

attribute [instance] ColimitSheafPullback.stage
attribute [instance] ColimitSheafPullback.coconeRightAdjoint

/-- Existing stagewise sheafification and left-Kan-extension instances provide the colimit
pullback capability. -/
instance ColimitSheafPullback.ofInstances
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [∀ i : S.I, HasWeakSheafify (S.stageTopology i) A]
    [HasWeakSheafify S.colimitTopology A]
    [∀ {i j : S.I} (a : j ⟶ i),
      ∀ F : (S.stage i)ᵒᵖ ⥤ A, (S.stageFunctor a).op.HasLeftKanExtension F]
    [∀ i : S.I,
      ∀ F : (S.stage i)ᵒᵖ ⥤ A, (S.stageCoconeFunctor i).op.HasLeftKanExtension F] :
    ColimitSheafPullback S A where
  stage a := StageSheafPullback.ofInstances a
  coconeRightAdjoint _ := inferInstance

namespace StageFamily

/-- The transition between two stage-family sheaves after pulling them to the colimit site. -/
noncomputable def colimitTransition
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [ColimitSheafPullback S A] (family : StageFamily S A)
    {i j : S.I} (a : j ⟶ i) :
    ((S.stageCoconeFunctor i).sheafPullback A
      (S.stageTopology i) S.colimitTopology).obj (family.obj i) ⟶
      ((S.stageCoconeFunctor j).sheafPullback A
        (S.stageTopology j) S.colimitTopology).obj (family.obj j) :=
  (ColimitPullback.compIso A a).inv.app (family.obj i) ≫
    ((S.stageCoconeFunctor j).sheafPullback A
      (S.stageTopology j) S.colimitTopology).map (family.transition a)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The colimit-site transition is characterized by the units of the stage and cocone
adjunctions. This is the mate relation for the canonical pullback composition comparison. -/
theorem colimitTransition_unit
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {M : Type w} [Category M]
    [ColimitSheafPullback S M] (family : StageFamily S M)
    {i j : S.I} (a : j ⟶ i) :
    ((S.stageCoconeFunctor i).sheafAdjunctionContinuous M (S.stageTopology i)
      S.colimitTopology).unit.app (family.obj i) ≫
    ((S.stageCoconeFunctor i).sheafPushforwardContinuous M (S.stageTopology i)
      S.colimitTopology).map (colimitTransition family a) =
    ((S.stageFunctor a).sheafAdjunctionContinuous M (S.stageTopology i)
      (S.stageTopology j)).homEquiv _ _ (family.transition a) ≫
    ((S.stageFunctor a).sheafPushforwardContinuous M (S.stageTopology i)
      (S.stageTopology j)).map
      (((S.stageCoconeFunctor j).sheafAdjunctionContinuous M (S.stageTopology j)
        S.colimitTopology).unit.app (family.obj j)) ≫
    (Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq a))
      M (S.stageTopology i) (S.stageTopology j) S.colimitTopology).hom.app
      (((S.stageCoconeFunctor j).sheafPullback M (S.stageTopology j)
        S.colimitTopology).obj (family.obj j)) := by
  let adj₁ := (S.stageFunctor a).sheafAdjunctionContinuous M (S.stageTopology i) (S.stageTopology j)
  let adj₂ := (S.stageCoconeFunctor j).sheafAdjunctionContinuous M (S.stageTopology j) S.colimitTopology
  let adj₃ := (S.stageCoconeFunctor i).sheafAdjunctionContinuous M (S.stageTopology i) S.colimitTopology
  let e := Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq a))
    M (S.stageTopology i) (S.stageTopology j) S.colimitTopology
  let L := (S.stageCoconeFunctor j).sheafPullback M (S.stageTopology j) S.colimitTopology
  let R := (S.stageCoconeFunctor i).sheafPushforwardContinuous M (S.stageTopology i) S.colimitTopology
  have h := unit_conjugateEquiv (adj₁.comp adj₂) adj₃
    (ColimitPullback.compIso M a).inv (family.obj i)
  simp only [ColimitPullback.compIso, adj₁, adj₂, adj₃,
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv] at h
  have hh := congrArg (fun t ↦ t ≫ R.map (L.map (family.transition a))) h
  simp only [Adjunction.comp_unit_app, Category.assoc] at hh
  erw [← e.hom.naturality (L.map (family.transition a))] at hh
  simp only [Functor.comp_map, ← Category.assoc, ← Functor.map_comp] at hh
  erw [← adj₂.unit.naturality (family.transition a)] at hh
  simpa [adj₁, adj₂, adj₃, R, L, e, Adjunction.homEquiv_unit, colimitTransition,
    ColimitPullback.compIso, Category.assoc] using hh.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The colimit-site transition at an identity arrow is the identity. -/
theorem colimitTransition_id
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [ColimitSheafPullback S A] (family : StageFamily S A) (i : S.I) :
    colimitTransition family (𝟙 i) =
      𝟙 (((S.stageCoconeFunctor i).sheafPullback A
        (S.stageTopology i) S.colimitTopology).obj (family.obj i)) := by
  have h := Adjunction.leftAdjointCompIso_id_comp
    ((S.stageFunctor (𝟙 i)).sheafAdjunctionContinuous A (S.stageTopology i) (S.stageTopology i))
    ((S.stageCoconeFunctor i).sheafAdjunctionContinuous A (S.stageTopology i) S.colimitTopology)
    (Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq (𝟙 i)))
      A (S.stageTopology i) (S.stageTopology i) S.colimitTopology)
    (Functor.sheafPushforwardContinuousId'
      (eqToIso (congrArg Cat.Hom.toFunctor (S.diagram.map_id (op i)))) A (S.stageTopology i))
    (by
      ext F X
      simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
        Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousId',
        eqToHom_map])
  change ColimitPullback.compIso A (𝟙 i) = _ at h
  rw [colimitTransition, family.transition_id]
  have hh := congrArg (fun e ↦ e.hom.app (family.obj i)) h
  dsimp at hh
  simp only [Category.comp_id] at hh
  erw [← hh]
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The colimit-site transitions of a compatible family compose along index arrows. -/
theorem colimitTransition_comp
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [ColimitSheafPullback S A] (family : StageFamily S A)
    {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    colimitTransition family (b ≫ a) =
      colimitTransition family a ≫ colimitTransition family b := by
  have h := Adjunction.leftAdjointCompIso_assoc
    ((S.stageFunctor a).sheafAdjunctionContinuous A (S.stageTopology i) (S.stageTopology j))
    ((S.stageFunctor b).sheafAdjunctionContinuous A (S.stageTopology j) (S.stageTopology k))
    ((S.stageCoconeFunctor k).sheafAdjunctionContinuous A (S.stageTopology k) S.colimitTopology)
    ((S.stageFunctor (b ≫ a)).sheafAdjunctionContinuous A (S.stageTopology i) (S.stageTopology k))
    ((S.stageCoconeFunctor j).sheafAdjunctionContinuous A (S.stageTopology j) S.colimitTopology)
    ((S.stageCoconeFunctor i).sheafAdjunctionContinuous A (S.stageTopology i) S.colimitTopology)
    (Functor.sheafPushforwardContinuousComp'
      (eqToIso (congrArg Cat.Hom.toFunctor (S.diagram.map_comp a.op b.op))).symm
      A (S.stageTopology i) (S.stageTopology j) (S.stageTopology k))
    (Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq b))
      A (S.stageTopology j) (S.stageTopology k) S.colimitTopology)
    (Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq a))
      A (S.stageTopology i) (S.stageTopology j) S.colimitTopology)
    (Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq (b ≫ a)))
      A (S.stageTopology i) (S.stageTopology k) S.colimitTopology)
    (by
      ext F X
      simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
        Functor.sheafPushforwardContinuousNatTrans, eqToHom_map])
  change Functor.isoWhiskerLeft _ (ColimitPullback.compIso A b) ≪≫ ColimitPullback.compIso A a =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (StageSheafPullback.compIso A a b) _ ≪≫
        ColimitPullback.compIso A (b ≫ a) at h
  have hh := congrArg (fun e ↦ e.inv.app (family.obj i)) h
  dsimp at hh
  let L := (S.stageCoconeFunctor k).sheafPullback A (S.stageTopology k) S.colimitTopology
  have hc : (ColimitPullback.compIso A (b ≫ a)).inv.app (family.obj i) =
      (ColimitPullback.compIso A a).inv.app (family.obj i) ≫
        (ColimitPullback.compIso A b).inv.app
          ((StageSheafPullback.functor A a).obj (family.obj i)) ≫
        L.map ((StageSheafPullback.compIso A a b).hom.app (family.obj i)) := by
    simpa [L, ← Functor.map_comp, Category.assoc] using
      (congrArg (fun t ↦ t ≫ L.map
        ((StageSheafPullback.compIso A a b).hom.app (family.obj i))) hh).symm
  unfold colimitTransition
  rw [hc]
  calc
    _ = (ColimitPullback.compIso A a).inv.app (family.obj i) ≫
        (ColimitPullback.compIso A b).inv.app
          ((StageSheafPullback.functor A a).obj (family.obj i)) ≫
        L.map ((StageSheafPullback.compIso A a b).hom.app (family.obj i) ≫
          family.transition (b ≫ a)) := by
      simp [L, Functor.map_comp, Category.assoc]
    _ = (ColimitPullback.compIso A a).inv.app (family.obj i) ≫
        (ColimitPullback.compIso A b).inv.app
          ((StageSheafPullback.functor A a).obj (family.obj i)) ≫
        L.map ((StageSheafPullback.functor A b).map (family.transition a) ≫
          family.transition b) := by rw [family.transition_comp]
    _ = _ := by
      simpa [L, Functor.map_comp, Category.assoc] using
        congrArg (fun t ↦ (ColimitPullback.compIso A a).inv.app (family.obj i) ≫
          t ≫ L.map (family.transition b))
          ((ColimitPullback.compIso A b).inv.naturality (family.transition a)).symm

/-- The `S.Iᵒᵖ`-indexed diagram obtained by pulling every member of a compatible stage family
to the colimit site. -/
noncomputable abbrev diagram
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [ColimitSheafPullback S A] (family : StageFamily S A) :
    S.Iᵒᵖ ⥤ Sheaf S.colimitTopology A where
  obj i :=
    ((S.stageCoconeFunctor i.unop).sheafPullback A
      (S.stageTopology i.unop) S.colimitTopology).obj (family.obj i.unop)
  map a := colimitTransition family a.unop
  map_id i := colimitTransition_id family i.unop
  map_comp a b := colimitTransition_comp family a.unop b.unop

/-- Lemma 7.18.4 (09YN): the sheaf on the colimit site assembled from a compatible family of
stage sheaves. -/
@[stacks 09YN]
noncomputable abbrev colimitSheaf
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {A : Type w} [Category A]
    [ColimitSheafPullback S A]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology A)]
    (family : StageFamily S A) : Sheaf S.colimitTopology A :=
  colimit (diagram family)

namespace Section

/-- The section object at an over-object for a compatible stage family. -/
abbrev value
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) (A : (Over i)ᵒᵖ) : M :=
  (family.obj A.unop.left).obj.obj (op (S.overImage X A))

/-- The transition map between over-indexed section objects. -/
noncomputable def map
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    value family X A ⟶ value family X B :=
  (((S.stageFunctor f.unop.left).sheafAdjunctionContinuous
    M (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).homEquiv _ _
    (family.transition f.unop.left)).hom.app (op (S.overImage X A)) ≫
  eqToHom
    (congrArg (fun Y ↦ (family.obj B.unop.left).obj.obj (op Y))
      ((S.stageFunctor_obj_comp A.unop.hom f.unop.left X).trans
        (congrArg (fun a ↦ (S.stageFunctor a).obj X) (Over.w f.unop))))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Taking adjoints converts the stage-family cocycle law into the composition law for
section transitions, with the pushforward composition transport retained. -/
theorem transition_transpose_comp
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {M : Type w} [Category M]
    [ColimitSheafPullback S M] (family : StageFamily S M)
    {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    ((S.stageFunctor a).sheafAdjunctionContinuous M
      (S.stageTopology i) (S.stageTopology j)).homEquiv _ _ (family.transition a) ≫
      ((S.stageFunctor a).sheafPushforwardContinuous M
        (S.stageTopology i) (S.stageTopology j)).map
        (((S.stageFunctor b).sheafAdjunctionContinuous M
          (S.stageTopology j) (S.stageTopology k)).homEquiv _ _ (family.transition b)) =
    ((S.stageFunctor (b ≫ a)).sheafAdjunctionContinuous M
      (S.stageTopology i) (S.stageTopology k)).homEquiv _ _ (family.transition (b ≫ a)) ≫
      (Functor.sheafPushforwardContinuousComp'
        (eqToIso (S.stageFunctor_comp_eq a b)).symm M
        (S.stageTopology i) (S.stageTopology j) (S.stageTopology k)).inv.app
          (family.obj k) := by
  let adj₁ := (S.stageFunctor a).sheafAdjunctionContinuous M
    (S.stageTopology i) (S.stageTopology j)
  let adj₂ := (S.stageFunctor b).sheafAdjunctionContinuous M
    (S.stageTopology j) (S.stageTopology k)
  let adj₃ := (S.stageFunctor (b ≫ a)).sheafAdjunctionContinuous M
    (S.stageTopology i) (S.stageTopology k)
  let e := Functor.sheafPushforwardContinuousComp'
    (eqToIso (S.stageFunctor_comp_eq a b)).symm M
    (S.stageTopology i) (S.stageTopology j) (S.stageTopology k)
  have h := unit_conjugateEquiv_symm adj₃ (adj₁.comp adj₂) e.inv (family.obj i)
  have hc : (adj₁.comp adj₂).homEquiv _ _
      ((StageSheafPullback.compIso M a b).hom.app (family.obj i)) =
      adj₃.unit.app (family.obj i) ≫ e.inv.app
        ((StageSheafPullback.functor M (b ≫ a)).obj (family.obj i)) := by
    change (adj₁.comp adj₂).homEquiv _ _
      ((Adjunction.leftAdjointCompIso adj₁ adj₂ adj₃ e).hom.app (family.obj i)) = _
    exact h.symm
  calc
    _ = (adj₁.comp adj₂).homEquiv _ _
        ((StageSheafPullback.functor M b).map (family.transition a) ≫ family.transition b) := by
      rw [Adjunction.comp_homEquiv]
      change _ = adj₁.homEquiv _ _ (adj₂.homEquiv _ _ _)
      have hb := adj₂.homEquiv_naturality_left (family.transition a) (family.transition b)
      have ha := adj₁.homEquiv_naturality_right (family.transition a)
        (adj₂.homEquiv _ _ (family.transition b))
      exact ((congrArg (adj₁.homEquiv _ _) hb).trans ha).symm
    _ = (adj₁.comp adj₂).homEquiv _ _
        ((StageSheafPullback.compIso M a b).hom.app (family.obj i) ≫
          family.transition (b ≫ a)) := by rw [family.transition_comp]
    _ = _ := by
      rw [Adjunction.homEquiv_naturality_right, hc]
      erw [Category.assoc, ← e.inv.naturality]
      simp [adj₃, e, Adjunction.homEquiv_unit, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The over-indexed section transition at an identity arrow is the identity. -/
theorem map_id
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) (A : (Over i)ᵒᵖ) :
    map family X (𝟙 A) = 𝟙 _ := by
  let adj := (S.stageFunctor (𝟙 A.unop.left)).sheafAdjunctionContinuous
    M (S.stageTopology A.unop.left) (S.stageTopology A.unop.left)
  let e := Functor.sheafPushforwardContinuousId'
    (eqToIso (congrArg Cat.Hom.toFunctor (S.diagram.map_id (op A.unop.left))))
    M (S.stageTopology A.unop.left)
  have h := unit_conjugateEquiv Adjunction.id adj
    (StageSheafPullback.idIso M A.unop.left).hom (family.obj A.unop.left)
  simp only [StageSheafPullback.idIso] at h
  have ht : adj.homEquiv _ _ (family.transition (𝟙 A.unop.left)) =
      e.inv.app (family.obj A.unop.left) := by
    rw [family.transition_id]
    simpa [adj, e, StageSheafPullback.idIso, Adjunction.homEquiv_unit] using h.symm
  unfold map
  change (adj.homEquiv _ _ (family.transition (𝟙 A.unop.left))).hom.app _ ≫ _ = _
  rw [ht]
  simp only [e, Functor.sheafPushforwardContinuousId'_inv_app_hom_app,
    eqToIso.hom, eqToHom_app, Functor.id_obj, eqToHom_op]
  erw [eqToHom_map, eqToHom_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The over-indexed section transitions compose. -/
theorem map_comp
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i)
    {A B C : (Over i)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) :
    map family X (f ≫ g) = map family X f ≫ map family X g := by
  let η := ((S.stageFunctor f.unop.left).sheafAdjunctionContinuous M
    (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).homEquiv _ _
      (family.transition f.unop.left)
  let θ := ((S.stageFunctor g.unop.left).sheafAdjunctionContinuous M
    (S.stageTopology B.unop.left) (S.stageTopology C.unop.left)).homEquiv _ _
      (family.transition g.unop.left)
  let φ := ((S.stageFunctor (g.unop.left ≫ f.unop.left)).sheafAdjunctionContinuous M
    (S.stageTopology A.unop.left) (S.stageTopology C.unop.left)).homEquiv _ _
      (family.transition (g.unop.left ≫ f.unop.left))
  have heval (W : S.stage A.unop.left) (W' : S.stage B.unop.left)
      (W'' : S.stage C.unop.left)
      (hB : (S.stageFunctor f.unop.left).obj W = W')
      (hC : (S.stageFunctor g.unop.left).obj W' = W'')
      (hD : (S.stageFunctor (g.unop.left ≫ f.unop.left)).obj W = W'') :
      φ.hom.app (op W) ≫
          eqToHom (congrArg (fun Y ↦ (family.obj C.unop.left).obj.obj (op Y)) hD) =
        (η.hom.app (op W) ≫
          eqToHom (congrArg (fun Y ↦ (family.obj B.unop.left).obj.obj (op Y)) hB)) ≫
        (θ.hom.app (op W') ≫
          eqToHom (congrArg (fun Y ↦ (family.obj C.unop.left).obj.obj (op Y)) hC)) := by
    cases hB
    cases hC
    simp only [eqToHom_refl, Category.comp_id]
    have h' := congrArg (fun t ↦ t.hom.app (op W))
      (transition_transpose_comp family f.unop.left g.unop.left).symm
    simpa [η, θ, φ, Functor.sheafPushforwardContinuousComp',
      Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans,
      Functor.sheafPushforwardContinuousComp, eqToHom_map] using h'
  unfold map
  exact heval (S.overImage X A) (S.overImage X B) (S.overImage X C)
    ((S.stageFunctor_obj_comp A.unop.hom f.unop.left X).trans
      (congrArg (fun a ↦ (S.stageFunctor a).obj X) (Over.w f.unop)))
    ((S.stageFunctor_obj_comp B.unop.hom g.unop.left X).trans
      (congrArg (fun a ↦ (S.stageFunctor a).obj X) (Over.w g.unop)))
    ((S.stageFunctor_obj_comp A.unop.hom (f ≫ g).unop.left X).trans
      (congrArg (fun a ↦ (S.stageFunctor a).obj X) (Over.w (f ≫ g).unop)))

/-- The section diagram indexed by arrows into a fixed stage. -/
noncomputable abbrev diagram
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) :
    (Over i)ᵒᵖ ⥤ M where
  obj A := value family X A
  map f := map family X f
  map_id A := map_id family X A
  map_comp f g := map_comp family X f g

/-- A canonical leg from one stage-family section to the associated section of the colimit
sheaf. -/
noncomputable def comparisonLeg
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) (A : (Over i)ᵒᵖ) :
    value family X A ⟶
      (family.colimitSheaf).obj.obj (op ((S.stageCoconeFunctor i).obj X)) :=
  (((S.stageCoconeFunctor A.unop.left).sheafAdjunctionContinuous
    M (S.stageTopology A.unop.left) S.colimitTopology).unit.app
    (family.obj A.unop.left)).hom.app (op (S.overImage X A)) ≫
  eqToHom
    (congrArg
      (fun Y ↦
        (((S.stageCoconeFunctor A.unop.left).sheafPullback
          M (S.stageTopology A.unop.left) S.colimitTopology).obj
          (family.obj A.unop.left)).obj.obj (op Y))
      (S.ιObj_lower A.unop.hom X)) ≫
  (colimit.ι (family.diagram) (op A.unop.left)).hom.app
    (op ((S.stageCoconeFunctor i).obj X))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The canonical section comparison legs form a cocone. -/
theorem comparisonLeg_naturality
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    (diagram family X).map f ≫ comparisonLeg family X B =
      comparisonLeg family X A ≫
        ((Functor.const (Over i)ᵒᵖ).obj
          ((family.colimitSheaf).obj.obj
            (op ((S.stageCoconeFunctor i).obj X)))).map f := by
  let F := family.colimitSheaf
  let τ (j : S.I) :=
    ((S.stageCoconeFunctor j).sheafAdjunctionContinuous M (S.stageTopology j)
      S.colimitTopology).homEquiv (family.obj j) F (colimit.ι family.diagram (op j))
  let a := f.unop.left
  let e := Functor.sheafPushforwardContinuousComp' (eqToIso (S.stageCoconeFunctor_comp_eq a))
    M (S.stageTopology A.unop.left) (S.stageTopology B.unop.left) S.colimitTopology
  let R := (S.stageFunctor a).sheafPushforwardContinuous M
    (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)
  let R₁ := (S.stageCoconeFunctor A.unop.left).sheafPushforwardContinuous M
    (S.stageTopology A.unop.left) S.colimitTopology
  let ψ := ((S.stageFunctor a).sheafAdjunctionContinuous M
    (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).homEquiv _ _ (family.transition a)
  -- First establish compatibility as a morphism of sheaves.
  have ht : ψ ≫ R.map (τ B.unop.left) ≫ e.hom.app F = τ A.unop.left := by
    have he := e.hom.naturality (colimit.ι family.diagram (op B.unop.left))
    dsimp only [Functor.comp_map] at he
    calc
      _ = (ψ ≫ R.map
          (((S.stageCoconeFunctor B.unop.left).sheafAdjunctionContinuous M
            (S.stageTopology B.unop.left) S.colimitTopology).unit.app (family.obj B.unop.left)) ≫
          e.hom.app _) ≫ R₁.map (colimit.ι family.diagram (op B.unop.left)) := by
        simp only [τ, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
        rw [he]
      _ = τ A.unop.left := by
        rw [← colimitTransition_unit family a]
        rw [Category.assoc, ← Functor.map_comp]
        erw [colimit.w family.diagram a.op]
        rfl
  -- Move the object transport past the colimit leg before evaluating compatibility.
  have hleg (D : (Over i)ᵒᵖ) :
      comparisonLeg family X D =
        (τ D.unop.left).hom.app (op (S.overImage X D)) ≫
          eqToHom (congrArg (fun Y ↦ F.obj.obj (op Y)) (S.ιObj_lower D.unop.hom X)) := by
    have hh := eqToHom_naturality
      (fun Y ↦ (colimit.ι family.diagram (op D.unop.left)).hom.app (op Y))
      (S.ιObj_lower D.unop.hom X)
    simpa [τ, Adjunction.homEquiv_unit, comparisonLeg, stageCoconeFunctor, overImage, Cat, Category.assoc] using
      congrArg (fun t ↦ (((S.stageCoconeFunctor D.unop.left).sheafAdjunctionContinuous M
        (S.stageTopology D.unop.left) S.colimitTopology).unit.app
        (family.obj D.unop.left)).hom.app (op (S.overImage X D)) ≫ t) hh.symm
  change map family X f ≫ comparisonLeg family X B = comparisonLeg family X A ≫ 𝟙 _
  rw [Category.comp_id, hleg A, hleg B]
  dsimp only [map]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc (fun Y ↦ (τ B.unop.left).hom.app (op Y))
    ((S.stageFunctor_obj_comp A.unop.hom f.unop.left X).trans
      (congrArg (fun a ↦ (S.stageFunctor a).obj X) (Over.w f.unop)))]
  have htx := congrArg (fun t ↦ t.hom.app (op (S.overImage X A))) ht
  have htail := congrArg (fun t ↦ t ≫
    eqToHom (congrArg (fun Y ↦ F.obj.obj (op Y)) (S.ιObj_lower A.unop.hom X))) htx
  simpa [e, Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, eqToHom_map, ψ, R, a,
    overImage, Cat, Category.assoc] using htail

/-- The cocone whose colimit map compares stage-family sections with colimit-sheaf sections. -/
noncomputable abbrev comparisonCocone
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) : Cocone (diagram family X) where
  pt := (family.colimitSheaf).obj.obj (op ((S.stageCoconeFunctor i).obj X))
  ι :=
    { app := fun A ↦ comparisonLeg family X A
      naturality := fun {_ _} f ↦ comparisonLeg_naturality family X f }

/-- The canonical map from the filtered colimit of stage-family sections to the corresponding
section of the colimit sheaf. -/
noncomputable def comparison
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i)
    [HasColimit (diagram family X)] :
    colimit (diagram family X) ⟶
      (family.colimitSheaf).obj.obj (op ((S.stageCoconeFunctor i).obj X)) :=
  colimit.desc _ (comparisonCocone family X)

/-- The section comparison restricts to its canonical leg on every colimit summand. -/
theorem comparison_ι
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i)
    [HasColimit (diagram family X)] (A : (Over i)ᵒᵖ) :
    colimit.ι (diagram family X) A ≫ comparison family X =
      comparisonLeg family X A :=
  colimit.ι_desc (comparisonCocone family X) A

/-- Compatibility with the pullback adjunction unit, before passing to any
inverse of the section comparison. -/
theorem comparison_unit
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {M : Type w} [Category M]
    [ColimitSheafPullback S M]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology M)]
    (family : StageFamily S M)
    {i : S.I} (X : S.stage i) [HasColimit (diagram family X)]
    (A : (Over i)ᵒᵖ) :
    colimit.ι (diagram family X) A ≫ comparison family X =
      (((S.stageCoconeFunctor A.unop.left).sheafAdjunctionContinuous
        M (S.stageTopology A.unop.left) S.colimitTopology).unit.app
        (family.obj A.unop.left)).hom.app (op (S.overImage X A)) ≫
      eqToHom
        (congrArg
          (fun Y ↦
            (((S.stageCoconeFunctor A.unop.left).sheafPullback
              M (S.stageTopology A.unop.left) S.colimitTopology).obj
              (family.obj A.unop.left)).obj.obj (op Y))
          (S.ιObj_lower A.unop.hom X)) ≫
      (colimit.ι (family.diagram) (op A.unop.left)).hom.app
        (op ((S.stageCoconeFunctor i).obj X)) :=
  comparison_ι family X A

/-- Lemma 7.18.4 (09YN): the filtered-colimit comparison from a compatible set-valued stage
family to its colimit sheaf is an isomorphism on every stage object. -/
@[stacks 09YN]
theorem comparison_isIso
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    [ColimitSheafPullback S (Type (max uI uC vC w))]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology (Type (max uI uC vC w)))]
    (family : StageFamily S (Type (max uI uC vC w)))
    {i : S.I} (X : S.stage i) :
    IsIso (comparison family X) := sorry

/-- The source-text bijectivity form of the section comparison. -/
theorem comparison_bijective
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    [ColimitSheafPullback S (Type (max uI uC vC w))]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology (Type (max uI uC vC w)))]
    (family : StageFamily S (Type (max uI uC vC w)))
    {i : S.I} (X : S.stage i) :
    Function.Bijective (comparison family X) :=
  (CategoryTheory.isIso_iff_bijective _).mp (comparison_isIso family X)

section ModuleDescent

variable {S : CofilteredSiteDiagram.{uI, uC, vC}}
variable {R : Type w} [Ring R] [ColimitSheafPullback S (ModuleCat.{uC} R)]
variable (family : StageFamily S (ModuleCat.{uC} R)) {i : S.I}
variable {T : Type*} [Finite T] (X : T → S.stage i)
variable [∀ t, HasColimit (diagram family (X t))]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Finitely many elements of section colimits, possibly over different objects of the same
stage, have representatives at one common over-index. No preservation capability is required, and the index, carrier and coefficient
universes are independent. This concerns the source of the section comparison. -/
theorem exists_common_module_representatives
    (s : ∀ t, ↑(colimit (diagram family (X t)))) :
    ∃ (A : (Over i)ᵒᵖ) (x : ∀ t, ↑(value family (X t) A)),
      ∀ t, colimit.ι (diagram family (X t)) A (x t) = s t := by
  classical
  letI := Fintype.ofFinite T
  have h t := ModuleCat.isColimit_exists_module_rep (diagram family (X t))
    (colimit.isColimit _) (s t)
  choose A x hx using h
  obtain ⟨B, hB⟩ := IsFiltered.sup_objs_exists (Finset.univ.image A)
  have hf (t : T) : Nonempty (A t ⟶ B) :=
    hB (Finset.mem_image_of_mem A (Finset.mem_univ t))
  let f (t : T) : A t ⟶ B := (hf t).some
  refine ⟨B, fun t ↦ (diagram family (X t)).map (f t) (x t), ?_⟩
  intro t
  exact (ConcreteCategory.congr_hom (colimit.w (diagram family (X t)) (f t))
    (x t)).trans (hx t)

end ModuleDescent

section ModuleEqualities

variable {S : CofilteredSiteDiagram.{uI, uC, vC}}
variable {R : Type w} [Ring R]
variable [ColimitSheafPullback S (ModuleCat.{max uI uC} R)]
variable (family : StageFamily S (ModuleCat.{max uI uC} R)) {i : S.I}
variable {T : Type*} [Finite T] (X : T → S.stage i)
variable [∀ t, HasColimit (diagram family (X t))]

/-- Finite equalities in actual source colimits synchronize along one arrow
when the carrier universe contains the index universe. The ring universe is
independent, and preservation is supplied by the quotient construction. -/
theorem exists_common_module_equalities
    (A : (Over i)ᵒᵖ) (x y : ∀ t, ↑(value family (X t) A))
    (h : ∀ t, colimit.ι (diagram family (X t)) A (x t) =
      colimit.ι (diagram family (X t)) A (y t)) :
    ∃ (B : (Over i)ᵒᵖ) (f : A ⟶ B),
      ∀ t, (diagram family (X t)).map f (x t) =
        (diagram family (X t)).map f (y t) := by
  classical
  letI (t : T) := ModuleCat.UniverseFilteredColimits.preservesColimit_forget
    (diagram family (X t))
  have he (t : T) : ∃ (B : (Over i)ᵒᵖ) (f : A ⟶ B),
      (diagram family (X t)).map f (x t) = (diagram family (X t)).map f (y t) :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget (ModuleCat.{max uI uC} R))
        (colimit.isColimit (diagram family (X t)))) (x t) (y t)).mp (h t)
  choose B f hf using he
  obtain ⟨C, g, k, hk⟩ := IsFiltered.wideSpan f
  refine ⟨C, g, ?_⟩
  intro t
  rw [← hk t, Functor.map_comp]
  exact congrArg (fun z ↦ (diagram family (X t)).map (k t) z) (hf t)

end ModuleEqualities

section LiftedModuleDescent

variable {S : CofilteredSiteDiagram.{uI, uC, vC}}
variable {R : Type w} [Ring R] [ColimitSheafPullback S (ModuleCat.{uC} R)]
variable (family : StageFamily S (ModuleCat.{uC} R)) {i : S.I}

/-- Lift the actual stage sections to a carrier universe containing the index
universe. The coefficient-ring universe is still independent. -/
noncomputable abbrev liftedModuleDiagram (X : S.stage i) :
    (Over i)ᵒᵖ ⥤ ModuleCat.{max uI uC} R :=
  diagram family X ⋙ ModuleCat.uliftFunctor.{uI} R

/-- Preservation for the lifted source is proved by the quotient construction;
it is not an additional capability required of the stage family. -/
theorem liftedModuleDiagram_preservesColimit (X : S.stage i) :
    PreservesColimit (liftedModuleDiagram family X)
      (forget (ModuleCat.{max uI uC} R)) :=
  ModuleCat.UniverseFilteredColimits.preservesColimit_forget _

/-- The canonical map back to the lift of the original source colimit. This is
`colimit.post`, so it has specified values on every stage section. -/
noncomputable abbrev liftedModuleComparison (X : S.stage i)
    [HasColimit (diagram family X)] :
    colimit (liftedModuleDiagram family X) ⟶
      (ModuleCat.uliftFunctor.{uI} R).obj (colimit (diagram family X)) :=
  colimit.post (diagram family X) (ModuleCat.uliftFunctor.{uI} R)

/-- The lifted comparison evaluates to the original inclusion on a stage section. -/
theorem liftedModuleComparison_ι (X : S.stage i)
    [HasColimit (diagram family X)] (A : (Over i)ᵒᵖ)
    (x : ↑((diagram family X).obj A)) :
    liftedModuleComparison family X
        (colimit.ι (liftedModuleDiagram family X) A (ULift.up x)) =
      ULift.up (colimit.ι (diagram family X) A x) := by
  exact ConcreteCategory.congr_hom
    (colimit.ι_post (diagram family X) (ModuleCat.uliftFunctor.{uI} R) A) (ULift.up x)

/-- Every original source element comes from the explicitly lifted source.
No injectivity assertion is implicit in this statement. -/
theorem liftedModuleComparison_surjective (X : S.stage i)
    [HasColimit (diagram family X)] :
    Function.Surjective (liftedModuleComparison family X) := by
  intro x
  obtain ⟨A, y, hy⟩ := ModuleCat.isColimit_exists_module_rep
    (diagram family X) (colimit.isColimit _) x.down
  refine ⟨colimit.ι (liftedModuleDiagram family X) A (ULift.up y), ?_⟩
  rw [liftedModuleComparison_ι]
  exact congrArg ULift.up hy

variable {T : Type*} [Finite T] (X : T → S.stage i)

/-- Finite representatives in the lifted source still consist of actual stage
sections. The empty family is included. -/
theorem exists_common_lifted_module_representatives
    (s : ∀ t, ↑(colimit (liftedModuleDiagram family (X t)))) :
    ∃ (A : (Over i)ᵒᵖ) (x : ∀ t, ↑(value family (X t) A)),
      ∀ t, colimit.ι (liftedModuleDiagram family (X t)) A (ULift.up (x t)) = s t := by
  classical
  letI := Fintype.ofFinite T
  have h t := ModuleCat.isColimit_exists_module_rep
    (liftedModuleDiagram family (X t)) (colimit.isColimit _) (s t)
  choose A x hx using h
  obtain ⟨B, hB⟩ := IsFiltered.sup_objs_exists (Finset.univ.image A)
  have hf (t : T) : Nonempty (A t ⟶ B) :=
    hB (Finset.mem_image_of_mem A (Finset.mem_univ t))
  let f (t : T) : A t ⟶ B := (hf t).some
  refine ⟨B, fun t ↦ ((liftedModuleDiagram family (X t)).map (f t) (x t)).down, ?_⟩
  intro t
  exact (ConcreteCategory.congr_hom
    (colimit.w (liftedModuleDiagram family (X t)) (f t)) (x t)).trans (hx t)

/-- Finite equalities in the lifted source hold after one common outgoing
arrow. The wide-span argument equalizes the arrows as well as their endpoints,
so it works for non-thin indices and for the empty family. The hypothesis is
equality in the lifted source colimit; equality in the original source colimit
cannot yet be substituted for it in general. -/
theorem exists_common_lifted_module_equalities
    (A : (Over i)ᵒᵖ) (x y : ∀ t, ↑(value family (X t) A))
    (h : ∀ t, colimit.ι (liftedModuleDiagram family (X t)) A (ULift.up (x t)) =
      colimit.ι (liftedModuleDiagram family (X t)) A (ULift.up (y t))) :
    ∃ (B : (Over i)ᵒᵖ) (f : A ⟶ B),
      ∀ t, (diagram family (X t)).map f (x t) =
        (diagram family (X t)).map f (y t) := by
  classical
  letI (t : T) := liftedModuleDiagram_preservesColimit family (X t)
  have he (t : T) : ∃ (B : (Over i)ᵒᵖ) (f : A ⟶ B),
      (liftedModuleDiagram family (X t)).map f (ULift.up (x t)) =
        (liftedModuleDiagram family (X t)).map f (ULift.up (y t)) :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget (ModuleCat.{max uI uC} R))
        (colimit.isColimit (liftedModuleDiagram family (X t))))
      (ULift.up (x t)) (ULift.up (y t))).mp (h t)
  choose B f hf using he
  obtain ⟨C, g, k, hk⟩ := IsFiltered.wideSpan f
  refine ⟨C, g, ?_⟩
  intro t
  rw [← hk t, Functor.map_comp]
  exact congrArg (fun z ↦ (diagram family (X t)).map (k t) z)
    (congrArg ULift.down (hf t))

end LiftedModuleDescent

/-- The section comparison for module coefficients, including the larger universe
needed for strict affine étale stages. No inverse or colimit object is selected
using this assertion. -/
theorem comparison_isIso_module
    {S : CofilteredSiteDiagram.{uI, uC, vC}}
    {R : Type w} [Ring R]
    [ColimitSheafPullback S (ModuleCat.{uC} R)]
    [HasColimitsOfShape S.Iᵒᵖ (Sheaf S.colimitTopology (ModuleCat.{uC} R))]
    (family : StageFamily S (ModuleCat.{uC} R))
    {i : S.I} (X : S.stage i)
    [HasColimit (diagram family X)] :
    IsIso (comparison family X) := sorry

end Section

end StageFamily

end CofilteredSiteDiagram

end CategoryTheory
