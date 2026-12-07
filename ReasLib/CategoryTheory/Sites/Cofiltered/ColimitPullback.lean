module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.Cofiltered.Colimit.SheafPullback
public import ReasLib.CategoryTheory.Sites.ExactMorphismOfSites

/-!
# Pullback sections on cofiltered colimit sites

This file owns the sectionwise filtered-colimit comparison for pulling a
set-valued sheaf from one stage of a cofiltered site diagram to its colimit
site.  The colimit category and its topology are supplied by the lower
`Cofiltered.ColimitTopology` layer. The index, object, and morphism universes
are independent; coefficients live in any common upper universe. In particular,
objects in `Type (u + 1)` and coefficients `Type (u + 1)` are supported.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe uI uC vC w

namespace CategoryTheory

namespace CofilteredSiteDiagram

namespace ColimitPullback

/-- The transpose of the canonical composite-left-adjoint comparison is the
unit of the composite pullback followed by the right-adjoint comparison. -/
theorem homEquiv_leftAdjointCompIso_hom
    {C₀ C₁ C₂ : Type*} [Category C₀] [Category C₁] [Category C₂]
    {L₀₁ : C₀ ⥤ C₁} {L₁₂ : C₁ ⥤ C₂} {L₀₂ : C₀ ⥤ C₂}
    {R₁₀ : C₁ ⥤ C₀} {R₂₁ : C₂ ⥤ C₁} {R₂₀ : C₂ ⥤ C₀}
    (a : L₀₁ ⊣ R₁₀) (b : L₁₂ ⊣ R₂₁) (c : L₀₂ ⊣ R₂₀)
    (e : R₂₁ ⋙ R₁₀ ≅ R₂₀) (X : C₀) :
    a.homEquiv X _ (b.homEquiv _ _
      ((Adjunction.leftAdjointCompIso a b c e).hom.app X)) =
      c.unit.app X ≫ e.inv.app (L₀₂.obj X) := by
  calc
    _ = (a.comp b).homEquiv X _
        ((Adjunction.leftAdjointCompIso a b c e).hom.app X) := by
      rw [Adjunction.comp_homEquiv]
      rfl
    _ = _ := (unit_conjugateEquiv_symm c (a.comp b) e.inv X).symm

section
variable {C₀ C₁ C₂ C₃ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  {L₀₁ : C₀ ⥤ C₁} {L₁₂ : C₁ ⥤ C₂} {L₂₃ : C₂ ⥤ C₃}
  {L₀₂ : C₀ ⥤ C₂} {L₁₃ : C₁ ⥤ C₃} {L₀₃ : C₀ ⥤ C₃}
  {R₁₀ : C₁ ⥤ C₀} {R₂₁ : C₂ ⥤ C₁} {R₃₂ : C₃ ⥤ C₂}
  {R₂₀ : C₂ ⥤ C₀} {R₃₁ : C₃ ⥤ C₁} {R₃₀ : C₃ ⥤ C₀}
  (a : L₀₁ ⊣ R₁₀) (b : L₁₂ ⊣ R₂₁) (c : L₂₃ ⊣ R₃₂)
  (ab : L₀₂ ⊣ R₂₀) (bc : L₁₃ ⊣ R₃₁) (abc : L₀₃ ⊣ R₃₀)
  (eab : R₂₁ ⋙ R₁₀ ≅ R₂₀) (ebc : R₃₂ ⋙ R₂₁ ≅ R₃₁)
  (eabc : R₃₁ ⋙ R₁₀ ≅ R₃₀) (eabc' : R₃₂ ⋙ R₂₀ ≅ R₃₀)
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transposed composite-pullback comparisons compose whenever the right-adjoint
comparisons satisfy their canonical associativity square. -/
theorem homEquiv_leftAdjointCompIso_comp (X : C₀)
    (h : ∀ Z, eabc'.inv.app Z ≫ eab.inv.app (R₃₂.obj Z) =
      eabc.inv.app Z ≫ R₁₀.map (ebc.inv.app Z)) :
    b.homEquiv _ _ ((Adjunction.leftAdjointCompIso a b ab eab).hom.app X) ≫
      R₂₁.map (c.homEquiv _ _
        ((Adjunction.leftAdjointCompIso ab c abc eabc').hom.app X)) =
    bc.homEquiv _ _ ((Adjunction.leftAdjointCompIso a bc abc eabc).hom.app X) ≫
      ebc.inv.app (L₀₃.obj X) := by
  apply (a.homEquiv _ _).injective
  simp only [a.homEquiv_naturality_right,
    ColimitPullback.homEquiv_leftAdjointCompIso_hom]
  erw [Category.assoc, ← eab.inv.naturality]
  erw [← Category.assoc, ← ab.homEquiv_unit,
    ColimitPullback.homEquiv_leftAdjointCompIso_hom]
  simp only [Category.assoc, h]
end

section
variable {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} {Lid Rid : D ⥤ D}
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At an identity right adjoint, the transposed comparison is its canonical unit leg. -/
theorem homEquiv_leftAdjointCompIso_id (a : L ⊣ R) (b : Lid ⊣ Rid) (e : Rid ≅ 𝟭 D) (X : C) :
    b.homEquiv _ _ ((Adjunction.leftAdjointCompIso a b a
      (Functor.isoWhiskerRight e R ≪≫ Functor.leftUnitor R)).hom.app X) =
      e.inv.app (L.obj X) := by
  apply (a.homEquiv _ _).injective
  erw [ColimitPullback.homEquiv_leftAdjointCompIso_hom, a.homEquiv_unit]
  simp
end

/-- Transporting a sheaf and evaluating its identity-induced morphism transports only
its section type. -/
theorem sheaf_eqToHom_app_heq {C : Type*} [Category C] {J : GrothendieckTopology C}
    {H H' : Sheaf J (Type w)} (h : H = H') (W : Cᵒᵖ) (s : H.obj.obj W) :
    HEq (((eqToHom h).hom.app W) s) s := by
  cases h
  rfl

/-- Restriction along an equality of objects transports only the section type. -/
theorem presheaf_map_eqToHom_heq {C : Type*} [Category C] (H : Cᵒᵖ ⥤ Type w)
    {W W' : C} (h : W = W') (s : H.obj (op W')) :
    HEq (H.map (eqToHom h).op s) s := by
  cases h
  simp

/-- Pullback of set-valued sheaves along one transition functor of a cofiltered site diagram. -/
noncomputable abbrev stagePullback
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i j : S.I} (a : j ⟶ i) :
    Sheaf (S.stageTopology i) (Type (max uI uC vC w)) ⥤ Sheaf (S.stageTopology j) (Type (max uI uC vC w)) :=
  (S.stageFunctor a).sheafPullback (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Identity coherence with an explicit transport of the composite base arrow. -/
theorem pullbackTransition_id (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j : S.I} (a c : j ⟶ i) (hc : c = a)
    (hcomp : S.stageFunctor c = S.stageFunctor a ⋙ S.stageFunctor (𝟙 j)) :
    (((S.stageFunctor (𝟙 j)).sheafAdjunctionContinuous (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology j)).homEquiv _ _
      ((Adjunction.leftAdjointCompIso
        ((S.stageFunctor a).sheafAdjunctionContinuous (Type (max uI uC vC w))
          (S.stageTopology i) (S.stageTopology j))
        ((S.stageFunctor (𝟙 j)).sheafAdjunctionContinuous (Type (max uI uC vC w))
          (S.stageTopology j) (S.stageTopology j))
        ((S.stageFunctor c).sheafAdjunctionContinuous (Type (max uI uC vC w))
          (S.stageTopology i) (S.stageTopology j))
        (Functor.sheafPushforwardContinuousComp' (eqToIso hcomp).symm
          (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology j)
          (S.stageTopology j))).hom.app F)) ≫
      ((S.stageFunctor (𝟙 j)).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology j) (S.stageTopology j)).map
        (eqToHom (congrArg (fun d : j ⟶ i => (ColimitPullback.stagePullback S d).obj F) hc)) =
      (Functor.sheafPushforwardContinuousId' (eqToIso (S.stageFunctor_id_eq j))
        (Type (max uI uC vC w)) (S.stageTopology j)).inv.app
        ((ColimitPullback.stagePullback S a).obj F) := by
  subst c
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id]
  have he :
      Functor.sheafPushforwardContinuousComp' (eqToIso hcomp).symm
        (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology j) (S.stageTopology j) =
      Functor.isoWhiskerRight
        (Functor.sheafPushforwardContinuousId' (eqToIso (S.stageFunctor_id_eq j))
          (Type (max uI uC vC w)) (S.stageTopology j))
        ((S.stageFunctor a).sheafPushforwardContinuous (Type (max uI uC vC w))
          (S.stageTopology i) (S.stageTopology j)) ≪≫
        Functor.leftUnitor _ := by
    ext H X
    simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
      Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp,
      Functor.sheafPushforwardContinuousId', Functor.sheafPushforwardContinuousId]
  erw [he]
  exact homEquiv_leftAdjointCompIso_id _ _ _ F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition coherence for lowering, with the base-arrow transport explicit. -/
theorem pullbackTransition_comp (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j k l : S.I} (a : j ⟶ i) (b : k ⟶ j) (c : l ⟶ k)
    (f g : l ⟶ i) (hgf : g = f)
    (hf : S.stageFunctor f = S.stageFunctor a ⋙ S.stageFunctor (c ≫ b))
    (hg : S.stageFunctor g = S.stageFunctor (b ≫ a) ⋙ S.stageFunctor c) :
    let adj := fun {s t : S.I} (d : t ⟶ s) =>
      (S.stageFunctor d).sheafAdjunctionContinuous (Type (max uI uC vC w))
        (S.stageTopology s) (S.stageTopology t)
    let R := fun {s t : S.I} (d : t ⟶ s) =>
      (S.stageFunctor d).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology s) (S.stageTopology t)
    let eab := Functor.sheafPushforwardContinuousComp'
      (eqToIso (S.stageFunctor_comp_eq a b)).symm (Type (max uI uC vC w))
      (S.stageTopology i) (S.stageTopology j) (S.stageTopology k)
    let ebc := Functor.sheafPushforwardContinuousComp'
      (eqToIso (S.stageFunctor_comp_eq b c)).symm (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology k) (S.stageTopology l)
    let ef := Functor.sheafPushforwardContinuousComp' (eqToIso hf).symm
      (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology j) (S.stageTopology l)
    let eg := Functor.sheafPushforwardContinuousComp' (eqToIso hg).symm
      (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology k) (S.stageTopology l)
    let T := fun {s t : S.I} (a : s ⟶ i) (b : t ⟶ s) (d : t ⟶ i)
      (e : R b ⋙ R a ≅ R d) =>
      (adj b).homEquiv _ _ ((Adjunction.leftAdjointCompIso (adj a) (adj b) (adj d) e).hom.app F)
    T a b (b ≫ a) eab ≫ (R b).map
      (T (b ≫ a) c g eg ≫ (R c).map
        (eqToHom (congrArg (fun d : l ⟶ i => (stagePullback S d).obj F) hgf))) =
      T a (c ≫ b) f ef ≫ ebc.inv.app ((stagePullback S f).obj F) := by
  subst g
  dsimp only
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id]
  refine homEquiv_leftAdjointCompIso_comp _ _ _ _ _ _ _ _ _ _ F ?_
  intro H
  ext X
  simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp,
    -Functor.map_comp, -op_comp, eqToHom_map]

/-- The stage pullback associated to one object of the index over-category. -/
abbrev overPullback
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (A : (Over i)ᵒᵖ) :
    Sheaf (S.stageTopology i) (Type (max uI uC vC w)) ⥤ Sheaf (S.stageTopology A.unop.left) (Type (max uI uC vC w)) :=
  stagePullback S A.unop.hom

/-- The section type obtained by evaluating a stage pullback at the image of an object. -/
abbrev sectionValue
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    (A : (Over i)ᵒᵖ) : Type (max uI uC vC w) :=
  ((overPullback S A).obj F).obj.obj (op (S.overImage X A))

/-- The adjoint transpose of the canonical pullback-composition comparison. -/
noncomputable def sectionTransition
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    (overPullback S A).obj F ⟶
      ((S.stageFunctor f.unop.left).sheafPushforwardContinuous
        (Type (max uI uC vC w)) (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).obj
        ((overPullback S B).obj F) :=
  let h : f.unop.left ≫ A.unop.hom = B.unop.hom := Over.w f.unop
  let h' :
      (stagePullback S (f.unop.left ≫ A.unop.hom)).obj F =
        (overPullback S B).obj F :=
    congrArg (fun a : B.unop.left ⟶ i => (stagePullback S a).obj F) h
  (((S.stageFunctor f.unop.left).sheafAdjunctionContinuous
    (Type (max uI uC vC w)) (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).homEquiv _ _)
    ((S.stageSheafPullbackCompIso (Type (max uI uC vC w)) A.unop.hom f.unop.left).hom.app F ≫
      eqToHom h')

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the base arrow transports the canonical transpose along the induced
pullback equality. -/
theorem pullbackTransition_congr (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j k : S.I} (a : j ⟶ i) (b : k ⟶ j) (d e : k ⟶ i) (hde : d = e)
    (hd : S.stageFunctor d = S.stageFunctor a ⋙ S.stageFunctor b)
    (he : S.stageFunctor e = S.stageFunctor a ⋙ S.stageFunctor b) :
    let T := fun (d : k ⟶ i) (hd : S.stageFunctor d = S.stageFunctor a ⋙ S.stageFunctor b) =>
      ((S.stageFunctor b).sheafAdjunctionContinuous (Type (max uI uC vC w))
        (S.stageTopology j) (S.stageTopology k)).homEquiv _ _
        ((Adjunction.leftAdjointCompIso
          ((S.stageFunctor a).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology i) (S.stageTopology j))
          ((S.stageFunctor b).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology j) (S.stageTopology k))
          ((S.stageFunctor d).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology i) (S.stageTopology k))
          (Functor.sheafPushforwardContinuousComp' (eqToIso hd).symm
            (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology j)
            (S.stageTopology k))).hom.app F)
    T d hd ≫ ((S.stageFunctor b).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology k)).map
        (eqToHom (congrArg (fun d : k ⟶ i => (stagePullback S d).obj F) hde)) = T e he := by
  cases hde
  dsimp only
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The section transition is the direct canonical comparison with its target
base arrow, so its transport is independent of the proof of the over-category triangle. -/
theorem sectionTransition_eq (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    let h := (congrArg (fun d => S.stageFunctor d) (Over.w f.unop).symm).trans
      (S.stageFunctor_comp_eq A.unop.hom f.unop.left)
    sectionTransition S F f =
      ((S.stageFunctor f.unop.left).sheafAdjunctionContinuous (Type (max uI uC vC w))
        (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).homEquiv _ _
        ((Adjunction.leftAdjointCompIso
          ((S.stageFunctor A.unop.hom).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology i) (S.stageTopology A.unop.left))
          ((S.stageFunctor f.unop.left).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology A.unop.left) (S.stageTopology B.unop.left))
          ((S.stageFunctor B.unop.hom).sheafAdjunctionContinuous (Type (max uI uC vC w))
            (S.stageTopology i) (S.stageTopology B.unop.left))
          (Functor.sheafPushforwardContinuousComp' (eqToIso h).symm
            (Type (max uI uC vC w)) (S.stageTopology i) (S.stageTopology A.unop.left)
            (S.stageTopology B.unop.left))).hom.app F) := by
  dsimp only
  simp only [sectionTransition, Adjunction.homEquiv_naturality_right]
  exact pullbackTransition_congr S F _ _ _ _ (Over.w f.unop) _ _
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of sheaf transitions, before evaluation at the presenting object. -/
theorem sectionTransition_comp (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {A B C : (Over i)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) :
    sectionTransition S F f ≫
      ((S.stageFunctor f.unop.left).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology A.unop.left) (S.stageTopology B.unop.left)).map
        (sectionTransition S F g) =
      sectionTransition S F (f ≫ g) ≫
        (Functor.sheafPushforwardContinuousComp'
          (eqToIso (S.stageFunctor_comp_eq f.unop.left g.unop.left)).symm
          (Type (max uI uC vC w)) (S.stageTopology A.unop.left)
          (S.stageTopology B.unop.left) (S.stageTopology C.unop.left)).inv.app
          ((overPullback S C).obj F) := by
  simp only [sectionTransition_eq]
  refine homEquiv_leftAdjointCompIso_comp _ _ _ _ _ _ _ _ _ _ F ?_
  intro H
  ext X
  simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp,
    -Functor.map_comp, -op_comp, eqToHom_map]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity transition is the inverse unit comparison for pushforward. -/
theorem sectionTransition_id
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    (A : (Over i)ᵒᵖ) :
    sectionTransition S F (𝟙 A) =
      (Functor.sheafPushforwardContinuousId'
        (eqToIso (S.stageFunctor_id_eq A.unop.left)) (Type (max uI uC vC w))
        (S.stageTopology A.unop.left)).inv.app ((overPullback S A).obj F) := by
  simp only [sectionTransition, Adjunction.homEquiv_naturality_right]
  exact pullbackTransition_id S F A.unop.hom (𝟙 A.unop.left ≫ A.unop.hom)
    (Category.id_comp _) (S.stageFunctor_comp_eq _ _)

/-- The map on section types induced by an arrow of the opposite over-category. -/
noncomputable def sectionMap
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    sectionValue S F X A ⟶ sectionValue S F X B :=
  let hobj :
      (S.stageFunctor f.unop.left).obj (S.overImage X A) = S.overImage X B :=
    (S.stageFunctor_obj_comp A.unop.hom f.unop.left X).trans
      (congrArg (fun a : B.unop.left ⟶ i => (S.stageFunctor a).obj X) (Over.w f.unop))
  (sectionTransition S F f).hom.app (op (S.overImage X A)) ≫
    eqToHom (congrArg (fun Y => ((overPullback S B).obj F).obj.obj (op Y)) hobj)

/-- The section transition induced by an identity arrow is the identity map. -/
theorem sectionMap_id
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    (A : (Over i)ᵒᵖ) :
    sectionMap S F X (𝟙 A) = 𝟙 _ := by
  unfold sectionMap
  rw [sectionTransition_id]
  simp only [unop_id, Over.id_left,
    Functor.sheafPushforwardContinuousId'_inv_app_hom_app, eqToIso.hom,
    eqToHom_app, Functor.id_obj, eqToHom_op]
  erw [eqToHom_map, eqToHom_trans]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a coherent composite of sheaf transitions commutes with the
explicit transports of all three presenting objects. -/
theorem sectionMaps_comp_of_sheaf_comp (S : CofilteredSiteDiagram.{uI, uC, vC})
    {j k l : S.I} (b : k ⟶ j) (c : l ⟶ k)
    (P : Sheaf (S.stageTopology j) (Type (max uI uC vC w)))
    (Q : Sheaf (S.stageTopology k) (Type (max uI uC vC w)))
    (R : Sheaf (S.stageTopology l) (Type (max uI uC vC w)))
    (η : P ⟶ ((S.stageFunctor b).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology k)).obj Q)
    (θ : Q ⟶ ((S.stageFunctor c).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology k) (S.stageTopology l)).obj R)
    (φ : P ⟶ ((S.stageFunctor (c ≫ b)).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology l)).obj R)
    (h : η ≫ ((S.stageFunctor b).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology j) (S.stageTopology k)).map θ = φ ≫
        (Functor.sheafPushforwardContinuousComp'
          (eqToIso (S.stageFunctor_comp_eq b c)).symm (Type (max uI uC vC w))
          (S.stageTopology j) (S.stageTopology k) (S.stageTopology l)).inv.app R)
    (W : S.stage j) (W' : S.stage k) (W'' : S.stage l)
    (hB : (S.stageFunctor b).obj W = W') (hC : (S.stageFunctor c).obj W' = W'')
    (hD : (S.stageFunctor (c ≫ b)).obj W = W'') :
    φ.hom.app (op W) ≫ eqToHom (congrArg (fun Y => R.obj.obj (op Y)) hD) =
      (η.hom.app (op W) ≫ eqToHom (congrArg (fun Y => Q.obj.obj (op Y)) hB)) ≫
        (θ.hom.app (op W') ≫ eqToHom (congrArg (fun Y => R.obj.obj (op Y)) hC)) := by
  cases hB
  cases hC
  simp only [eqToHom_refl, Category.comp_id]
  have h' := congrArg (fun t => t.hom.app (op W)) h.symm
  simpa [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp,
    eqToHom_map] using h'
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Section transitions compose along the opposite over-category. -/
theorem sectionMap_comp
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    {A B C : (Over i)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) :
    sectionMap S F X (f ≫ g) = sectionMap S F X f ≫ sectionMap S F X g := by
  unfold sectionMap
  exact sectionMaps_comp_of_sheaf_comp S f.unop.left g.unop.left
    ((overPullback S A).obj F) ((overPullback S B).obj F) ((overPullback S C).obj F)
    (sectionTransition S F f) (sectionTransition S F g) (sectionTransition S F (f ≫ g))
    (sectionTransition_comp S F f g) (S.overImage X A) (S.overImage X B) (S.overImage X C)
    ((S.stageFunctor_obj_comp A.unop.hom f.unop.left X).trans
      (congrArg (fun d : B.unop.left ⟶ i => (S.stageFunctor d).obj X) (Over.w f.unop)))
    ((S.stageFunctor_obj_comp B.unop.hom g.unop.left X).trans
      (congrArg (fun d : C.unop.left ⟶ i => (S.stageFunctor d).obj X) (Over.w g.unop)))
    ((S.stageFunctor_obj_comp A.unop.hom (f ≫ g).unop.left X).trans
      (congrArg (fun d : C.unop.left ⟶ i => (S.stageFunctor d).obj X) (Over.w (f ≫ g).unop)))

/-- The filtered diagram of sections obtained from pullbacks along the over-category of an index object. -/
noncomputable abbrev sectionDiagram
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i) :
    (Over i)ᵒᵖ ⥤ Type (max uI uC vC w) where
  obj A := sectionValue S F X A
  map f := sectionMap S F X f
  map_id A := sectionMap_id S F X A
  map_comp f g := sectionMap_comp S F X f g

/-- One canonical leg from the stage-section diagram to the colimit-site pullback section type. -/
noncomputable def comparisonLeg
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    (A : (Over i)ᵒᵖ) :
    sectionValue S F X A ⟶
      ((((S.stageCoconeFunctor i).sheafPullback
        (Type (max uI uC vC w)) (S.stageTopology i) S.colimitTopology).obj F).obj.obj
        (op ((S.stageCoconeFunctor i).obj X))) :=
  let h :
      (S.stageCoconeFunctor A.unop.left).obj (S.overImage X A) =
        (S.stageCoconeFunctor i).obj X :=
    S.ιObj_lower A.unop.hom X
  (((S.stageCoconeFunctor A.unop.left).sheafAdjunctionContinuous
    (Type (max uI uC vC w)) (S.stageTopology A.unop.left) S.colimitTopology).unit.app
    ((overPullback S A).obj F)).hom.app (op (S.overImage X A)) ≫
  (((S.stageCoconeFunctor A.unop.left).sheafPushforwardContinuous
    (Type (max uI uC vC w)) (S.stageTopology A.unop.left) S.colimitTopology).map
    ((compIso (Type (max uI uC vC w)) A.unop.hom).hom.app F)).hom.app
    (op (S.overImage X A)) ≫
  eqToHom (congrArg
    (fun Y => ((((S.stageCoconeFunctor i).sheafPullback
      (Type (max uI uC vC w)) (S.stageTopology i) S.colimitTopology).obj F).obj.obj (op Y))) h)

/-- The canonical comparison legs form a cocone over the stage-section diagram. -/
theorem comparisonLeg_naturality
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    {A B : (Over i)ᵒᵖ} (f : A ⟶ B) :
    (sectionDiagram S F X).map f ≫ comparisonLeg S F X B =
      comparisonLeg S F X A ≫
        ((Functor.const (Over i)ᵒᵖ).obj
          ((((S.stageCoconeFunctor i).sheafPullback
            (Type (max uI uC vC w)) (S.stageTopology i) S.colimitTopology).obj F).obj.obj
            (op ((S.stageCoconeFunctor i).obj X)))).map f := sorry

/-- The canonical cocone whose colimit map is the pullback-section comparison. -/
noncomputable abbrev comparisonCocone
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i) :
    Cocone (sectionDiagram S F X) where
  pt :=
    ((((S.stageCoconeFunctor i).sheafPullback
      (Type (max uI uC vC w)) (S.stageTopology i) S.colimitTopology).obj F).obj.obj
      (op ((S.stageCoconeFunctor i).obj X)))
  ι :=
    { app := fun A => comparisonLeg S F X A
      naturality := fun {_ _} f => comparisonLeg_naturality S F X f }

/-- The canonical map from the filtered colimit of stage-pullback sections to the colimit-site
pullback section type. -/
noncomputable def comparison
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i) :
    colimit (sectionDiagram S F X) ⟶
      ((((S.stageCoconeFunctor i).sheafPullback
        (Type (max uI uC vC w)) (S.stageTopology i) S.colimitTopology).obj F).obj.obj
        (op ((S.stageCoconeFunctor i).obj X))) :=
  colimit.desc _ (comparisonCocone S F X)

/-- The pullback-section comparison is computed by its canonical leg on each summand. -/
theorem comparison_ι
    (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i)
    (A : (Over i)ᵒᵖ) :
    colimit.ι (sectionDiagram S F X) A ≫ comparison S F X = comparisonLeg S F X A :=
  colimit.ι_desc (comparisonCocone S F X) A

/-- Each cocone functor from a stage site to the colimit site is a morphism of sites. -/
@[stacks 0A35 "(1)"]
theorem stageCocone_isMorphismOfSites
    (S : CofilteredSiteDiagram.{uI, uC, vC}) (i : S.I)
    [HasWeakSheafify S.colimitTopology (Type (max uI uC vC w))]
    [∀ P : (S.stage i)ᵒᵖ ⥤ Type (max uI uC vC w),
      (S.stageCoconeFunctor i).op.HasLeftKanExtension P] :
    IsExactMorphismOfSites (S.stageTopology i) S.colimitTopology
      (S.stageCoconeFunctor i) := sorry

/-- The canonical filtered-colimit comparison on stage-pullback sections is invertible. -/
@[stacks 0A35 "(2)"]
theorem comparison_isIso
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i) :
    IsIso (comparison S F X) := sorry

/-- The source-text bijectivity formulation of the stage-pullback section comparison. -/
theorem comparison_bijective
    (S : CofilteredSiteDiagram.{uI, uC, vC})
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (X : S.stage i) :
    Function.Bijective (comparison S F X) :=
  (CategoryTheory.isIso_iff_bijective _).mp (comparison_isIso S F X)

end ColimitPullback

end CofilteredSiteDiagram

end CategoryTheory
