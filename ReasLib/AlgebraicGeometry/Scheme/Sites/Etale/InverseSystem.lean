module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.InverseSystem.Preorder
public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities

/-!
# Inverse images of abelian étale sheaves along affine-transition limits

This module owns the compatible abelian sheaf system on a directed inverse
system of schemes, together with the inverse-image diagram and colimit sheaf
`F = colim f_i⁻¹ F_i` on the small étale site of the limit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale

namespace PullbackCoherence

open Functor

/-- The actual pullback comparison, transported along the specified equality. -/
def siteComp {S₀ S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁)
    (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg) :
    smallEtalePullback f ⋙ smallEtalePullback g ≅ smallEtalePullback fg :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm ≪≫
    eqToIso (congrArg smallEtalePullback hfg)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma siteComp_fst {S₀ S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁)
    (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg) (U : S₀.Etale) :
    ((siteComp f g fg hfg).hom.app U).left ≫ pullback.fst U.hom fg =
      pullback.fst (pullback.snd U.hom f) g ≫ pullback.fst U.hom f := by
  subst fg
  simp [siteComp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma siteComp_snd {S₀ S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁)
    (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg) (U : S₀.Etale) :
    ((siteComp f g fg hfg).hom.app U).left ≫ pullback.snd U.hom fg =
      pullback.snd (pullback.snd U.hom f) g :=
  ((siteComp f g fg hfg).hom.app U).w

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma siteComp_assoc {S₀ S₁ S₂ S₃ : Scheme.{u}}
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (fg : S₂ ⟶ S₀) (gh : S₃ ⟶ S₁) (fgh : S₃ ⟶ S₀)
    (hfg : g ≫ f = fg) (hgh : h ≫ g = gh)
    (hfgh : gh ≫ f = fgh) (hfgh' : h ≫ fg = fgh) :
    isoWhiskerRight (siteComp f g fg hfg) (smallEtalePullback h) ≪≫
        siteComp fg h fgh hfgh' =
      Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (smallEtalePullback f) (siteComp g h gh hgh) ≪≫
          siteComp f gh fgh hfgh := by
  ext U : 3
  change (smallEtalePullback h).map ((siteComp f g fg hfg).hom.app U) ≫
      (siteComp fg h fgh hfgh').hom.app U =
    𝟙 _ ≫ (siteComp g h gh hgh).hom.app ((smallEtalePullback f).obj U) ≫
      (siteComp f gh fgh hfgh).hom.app U
  erw [Category.id_comp]
  apply MorphismProperty.Over.Hom.ext
  change ((smallEtalePullback h).map ((siteComp f g fg hfg).hom.app U)).left ≫
      ((siteComp fg h fgh hfgh').hom.app U).left =
    ((siteComp g h gh hgh).hom.app ((smallEtalePullback f).obj U)).left ≫
      ((siteComp f gh fgh hfgh).hom.app U).left
  apply pullback.hom_ext
  · have hm :
        ((smallEtalePullback h).map ((siteComp f g fg hfg).hom.app U)).left ≫
            pullback.fst ((smallEtalePullback fg).obj U).hom h =
          pullback.fst ((smallEtalePullback f ⋙ smallEtalePullback g).obj U).hom h ≫
            ((siteComp f g fg hfg).hom.app U).left :=
      pullback.lift_fst _ _ _
    simp only [Category.assoc]
    erw [siteComp_fst fg h fgh hfgh' U, siteComp_fst f gh fgh hfgh U,
      ← Category.assoc, hm, Category.assoc, siteComp_fst f g fg hfg U,
      siteComp_fst_assoc g h gh hgh ((smallEtalePullback f).obj U)] <;> rfl
  · have hm :
        ((smallEtalePullback h).map ((siteComp f g fg hfg).hom.app U)).left ≫
            pullback.snd ((smallEtalePullback fg).obj U).hom h =
          pullback.snd ((smallEtalePullback f ⋙ smallEtalePullback g).obj U).hom h :=
      pullback.lift_snd _ _ _
    simp only [Category.assoc]
    erw [siteComp_snd fg h fgh hfgh' U, siteComp_snd f gh fgh hfgh U, hm,
      siteComp_snd g h gh hgh ((smallEtalePullback f).obj U)]
    rfl

section Coefficients

variable (A : Type v) [Category.{w} A]

/-- The composition comparison on continuous direct images for the actual
pullback comparison and its specified equality transport. -/
def pushforwardComp {S₀ S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁)
    (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg) :
    (smallEtalePullback g).sheafPushforwardContinuous A S₁.smallEtaleTopology S₂.smallEtaleTopology ⋙
      (smallEtalePullback f).sheafPushforwardContinuous A S₀.smallEtaleTopology S₁.smallEtaleTopology ≅
    (smallEtalePullback fg).sheafPushforwardContinuous A S₀.smallEtaleTopology S₂.smallEtaleTopology :=
  @Functor.sheafPushforwardContinuousComp'
    S₀.Etale inferInstance S₁.Etale inferInstance S₂.Etale inferInstance
    (smallEtalePullback f) (smallEtalePullback g) (smallEtalePullback fg)
    (siteComp f g fg hfg) A inferInstance
    S₀.smallEtaleTopology S₁.smallEtaleTopology S₂.smallEtaleTopology
    (smallEtalePullback_isContinuous f) (smallEtalePullback_isContinuous g)
    (smallEtalePullback_isContinuous fg)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison acts on sections by the inverse of the chart comparison. -/
theorem pushforwardComp_hom_app {S₀ S₁ S₂ : Scheme.{u}}
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg)
    (M : Sheaf S₂.smallEtaleTopology A) (U : S₀.Etaleᵒᵖ) :
    ((pushforwardComp A f g fg hfg).hom.app M).hom.app U =
      M.obj.map ((siteComp f g fg hfg).inv.app U.unop).op := by
  exact Category.id_comp _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Continuous direct images inherit the associativity of the chart comparisons. -/
theorem pushforwardComp_assoc {S₀ S₁ S₂ S₃ : Scheme.{u}}
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (fg : S₂ ⟶ S₀) (gh : S₃ ⟶ S₁) (fgh : S₃ ⟶ S₀)
    (hfg : g ≫ f = fg) (hgh : h ≫ g = gh)
    (hfgh : gh ≫ f = fgh) (hfgh' : h ≫ fg = fgh) :
    isoWhiskerLeft
        ((smallEtalePullback h).sheafPushforwardContinuous A
          S₂.smallEtaleTopology S₃.smallEtaleTopology)
        (pushforwardComp A f g fg hfg) ≪≫ pushforwardComp A fg h fgh hfgh' =
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (pushforwardComp A g h gh hgh)
          ((smallEtalePullback f).sheafPushforwardContinuous A
            S₀.smallEtaleTopology S₁.smallEtaleTopology) ≪≫
          pushforwardComp A f gh fgh hfgh := by
  ext M U
  have he := (NatTrans.congr_app (congrArg Iso.inv
    (siteComp_assoc f g h fg gh fgh hfg hgh hfgh hfgh')) U.unop).trans
      (Category.comp_id _)
  change
    ((pushforwardComp A f g fg hfg).hom.app
        (((smallEtalePullback h).sheafPushforwardContinuous A
          S₂.smallEtaleTopology S₃.smallEtaleTopology).obj M)).hom.app U ≫
      ((pushforwardComp A fg h fgh hfgh').hom.app M).hom.app U =
    𝟙 _ ≫
      (((pushforwardComp A g h gh hgh).hom.app M).hom.app
          ((smallEtalePullback f).op.obj U) ≫
        ((pushforwardComp A f gh fgh hfgh).hom.app M).hom.app U)
  refine Eq.trans ?_ (Category.id_comp _).symm
  erw [pushforwardComp_hom_app, pushforwardComp_hom_app,
    pushforwardComp_hom_app, pushforwardComp_hom_app]
  change
    M.obj.map ((smallEtalePullback h).map
        ((siteComp f g fg hfg).inv.app U.unop)).op ≫
      M.obj.map ((siteComp fg h fgh hfgh').inv.app U.unop).op =
    M.obj.map ((siteComp g h gh hgh).inv.app ((smallEtalePullback f).obj U.unop)).op ≫
      M.obj.map ((siteComp f gh fgh hfgh).inv.app U.unop).op
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun (t : _ ⟶ _) => M.obj.map t.op) he

variable [hAdj : ∀ {S T : Scheme.{u}} (f : T ⟶ S),
    ((smallEtalePullback f).sheafPushforwardContinuous A
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

/-- The existing sheaf adjunction, with continuity and the original right-adjoint
instance supplied explicitly even after unfolding the chart pullback. -/
def sheafAdjunction {S T : Scheme.{u}} (f : T ⟶ S) :
    (smallEtalePullback f).sheafPullback A S.smallEtaleTopology T.smallEtaleTopology ⊣
      (smallEtalePullback f).sheafPushforwardContinuous A
        S.smallEtaleTopology T.smallEtaleTopology :=
  @Functor.sheafAdjunctionContinuous S.Etale inferInstance T.Etale inferInstance
    (smallEtalePullback f) A inferInstance S.smallEtaleTopology T.smallEtaleTopology
    (smallEtalePullback_isContinuous f) (hAdj f)

/-- The inverse-image comparison obtained from the actual chart comparison. -/
def sheafComp {S₀ S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁)
    (fg : S₂ ⟶ S₀) (hfg : g ≫ f = fg) :
    (smallEtalePullback f).sheafPullback A S₀.smallEtaleTopology S₁.smallEtaleTopology ⋙
      (smallEtalePullback g).sheafPullback A S₁.smallEtaleTopology S₂.smallEtaleTopology ≅
    (smallEtalePullback fg).sheafPullback A S₀.smallEtaleTopology S₂.smallEtaleTopology :=
  Adjunction.leftAdjointCompIso (sheafAdjunction A f) (sheafAdjunction A g)
    (sheafAdjunction A fg) (pushforwardComp A f g fg hfg)

/-- The two parenthesizations of the specified inverse-image comparisons agree. -/
theorem sheafComp_assoc {S₀ S₁ S₂ S₃ : Scheme.{u}}
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (fg : S₂ ⟶ S₀) (gh : S₃ ⟶ S₁) (fgh : S₃ ⟶ S₀)
    (hfg : g ≫ f = fg) (hgh : h ≫ g = gh)
    (hfgh : gh ≫ f = fgh) (hfgh' : h ≫ fg = fgh) :
    isoWhiskerLeft
        ((smallEtalePullback f).sheafPullback A S₀.smallEtaleTopology S₁.smallEtaleTopology)
        (sheafComp A g h gh hgh) ≪≫ sheafComp A f gh fgh hfgh =
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (sheafComp A f g fg hfg)
          ((smallEtalePullback h).sheafPullback A S₂.smallEtaleTopology S₃.smallEtaleTopology) ≪≫
          sheafComp A fg h fgh hfgh' := by
  exact Adjunction.leftAdjointCompIso_assoc
    (sheafAdjunction A f) (sheafAdjunction A g) (sheafAdjunction A h)
    (sheafAdjunction A fg) (sheafAdjunction A gh) (sheafAdjunction A fgh)
    (pushforwardComp A f g fg hfg) (pushforwardComp A g h gh hgh)
    (pushforwardComp A f gh fgh hfgh) (pushforwardComp A fg h fgh hfgh')
    (pushforwardComp_assoc A f g h fg gh fgh hfg hgh hfgh hfgh')

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse-component version, useful for inverse-system transition maps. -/
theorem sheafComp_inv_app_assoc {S₀ S₁ S₂ S₃ : Scheme.{u}}
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) (h : S₃ ⟶ S₂)
    (fg : S₂ ⟶ S₀) (gh : S₃ ⟶ S₁) (fgh : S₃ ⟶ S₀)
    (hfg : g ≫ f = fg) (hgh : h ≫ g = gh)
    (hfgh : gh ≫ f = fgh) (hfgh' : h ≫ fg = fgh)
    (F : Sheaf S₀.smallEtaleTopology A) :
    (sheafComp A fg h fgh hfgh').inv.app F ≫
        ((smallEtalePullback h).sheafPullback A S₂.smallEtaleTopology S₃.smallEtaleTopology).map
          ((sheafComp A f g fg hfg).inv.app F) =
      (sheafComp A f gh fgh hfgh).inv.app F ≫
        (sheafComp A g h gh hgh).inv.app
          (((smallEtalePullback f).sheafPullback A
            S₀.smallEtaleTopology S₁.smallEtaleTopology).obj F) := by
  exact (Category.comp_id _).symm.trans
    (NatTrans.congr_app (congrArg Iso.inv
      (sheafComp_assoc A f g h fg gh fgh hfg hgh hfgh hfgh')) F).symm

end Coefficients

end PullbackCoherence

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})

/-- The transition-map composition equality obtained directly from functoriality.

This local form avoids using the general `OrderDualInverseSystem.transitionMap_comp`
lemma as data in the canonical comparison isomorphisms below. -/
theorem transitionMap_comp_explicit {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    OrderDualInverseSystem.transitionMap D (le_trans hij hjk) =
      OrderDualInverseSystem.transitionMap D hjk ≫
        OrderDualInverseSystem.transitionMap D hij := by
  change D.map (homOfLE (OrderDual.toDual_le_toDual.mpr (le_trans hij hjk))) =
    D.map (homOfLE (OrderDual.toDual_le_toDual.mpr hjk)) ≫
      D.map (homOfLE (OrderDual.toDual_le_toDual.mpr hij))
  rw [← D.map_comp]
  congr 1

variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S)
    (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [hAdj : ∀ {S T : Scheme.{u}} (f : T ⟶ S),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{v}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

/-- Pullback of abelian sheaves along a transition of an `OrderDual`-indexed inverse system. -/
abbrev transitionPullback {i j : I} (hij : i ≤ j) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf (D.obj (OrderDual.toDual j)).smallEtaleTopology AddCommGrpCat.{v} :=
  (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafPullback
    AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology

/-- Successive transition pullbacks are canonically isomorphic to pullback along the
composite transition. -/
def transitionPullbackCompIso {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    transitionPullback D hij ⋙ transitionPullback D hjk ≅
      transitionPullback D (le_trans hij hjk) :=
  let mapEq :
      OrderDualInverseSystem.transitionMap D (le_trans hij hjk) =
        OrderDualInverseSystem.transitionMap D hjk ≫
          OrderDualInverseSystem.transitionMap D hij :=
    transitionMap_comp_explicit D hij hjk
  let siteIso :
      smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ⋙
          smallEtalePullback (OrderDualInverseSystem.transitionMap D hjk) ≅
        smallEtalePullback (OrderDualInverseSystem.transitionMap D (le_trans hij hjk)) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (OrderDualInverseSystem.transitionMap D hjk)
        (OrderDualInverseSystem.transitionMap D hij)).symm ≪≫
      eqToIso (congrArg smallEtalePullback mapEq.symm)
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafAdjunctionContinuous
      AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology)
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hjk)).sheafAdjunctionContinuous
      AddCommGrpCat.{v} (D.obj (OrderDual.toDual j)).smallEtaleTopology (D.obj (OrderDual.toDual k)).smallEtaleTopology)
    ((smallEtalePullback
        (OrderDualInverseSystem.transitionMap D (le_trans hij hjk))).sheafAdjunctionContinuous
      AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual k)).smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso AddCommGrpCat.{v}
      (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology
      (D.obj (OrderDual.toDual k)).smallEtaleTopology)

/-- A compatible system of abelian sheaves on the small étale sites of a directed inverse
system of schemes. -/
structure AbelianSheafSystem where
  /-- The abelian sheaf on the small étale site of the scheme at `i`. -/
  obj (i : I) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}
  /-- The transition from the pullback of the sheaf at `i` to the sheaf at `j`. -/
  transition {i j : I} (hij : i ≤ j) :
    (transitionPullback D hij).obj (obj i) ⟶ obj j
  /-- Transition morphisms satisfy the three-index pullback cocycle law. -/
  transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (transitionPullbackCompIso D hij hjk).hom.app (obj i) ≫
        transition (le_trans hij hjk) =
      (transitionPullback D hjk).map (transition hij) ≫ transition hjk

namespace AbelianSheafSystem

variable {D : OrderDual I ⥤ Scheme.{u}}
variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]

/-- Construct an abelian sheaf system from stage sheaves, transitions, and the cocycle law. -/
def of
    (obj : (i : I) →
      Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v})
    (transition : ∀ {i j : I} (hij : i ≤ j),
      (transitionPullback D hij).obj (obj i) ⟶ obj j)
    (transition_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      (transitionPullbackCompIso D hij hjk).hom.app (obj i) ≫
          transition (le_trans hij hjk) =
        (transitionPullback D hjk).map (transition hij) ≫ transition hjk) :
    AbelianSheafSystem D where
  obj := obj
  transition := transition
  transition_comp := transition_comp

/-- The stage sheaf of `AbelianSheafSystem.of` is the supplied stage sheaf. -/
theorem of_obj
    (obj : (i : I) →
      Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v})
    (transition : ∀ {i j : I} (hij : i ≤ j),
      (transitionPullback D hij).obj (obj i) ⟶ obj j)
    (transition_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      (transitionPullbackCompIso D hij hjk).hom.app (obj i) ≫
          transition (le_trans hij hjk) =
        (transitionPullback D hjk).map (transition hij) ≫ transition hjk)
    (i : I) :
    (of obj transition transition_comp).obj i = obj i := rfl

/-- The transition of `AbelianSheafSystem.of` is the supplied transition morphism. -/
theorem of_transition
    (obj : (i : I) →
      Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v})
    (transition : ∀ {i j : I} (hij : i ≤ j),
      (transitionPullback D hij).obj (obj i) ⟶ obj j)
    (transition_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      (transitionPullbackCompIso D hij hjk).hom.app (obj i) ≫
          transition (le_trans hij hjk) =
        (transitionPullback D hjk).map (transition hij) ≫ transition hjk)
    {i j : I} (hij : i ≤ j) :
    (of obj transition transition_comp).transition hij = transition hij := rfl

end AbelianSheafSystem


variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable (c : Cone D)
variable [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]
variable [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]
variable (F : AbelianSheafSystem D)

/-- Pullback of abelian sheaves along a cone projection `f_i : X ⟶ X_i`. -/
def conePullback (i : I) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{v} :=
  @Functor.sheafPullback _ _ _ _
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) AddCommGrpCat.{v} _
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- Continuity of small étale pullback along a cone projection. -/
instance coneLeg_isContinuous (i : I) :
    (smallEtalePullback (c.π.app (OrderDual.toDual i))).IsContinuous
      (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology :=
  smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i))

/-- The small étale pushforward along a cone projection is a right adjoint. -/
instance coneLeg_sheafPushforward_isRightAdjoint (i : I) :
    ((smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology).IsRightAdjoint :=
  hAdj (c.π.app (OrderDual.toDual i))

/-- Sheaf adjunction along a cone projection, with continuity supplied explicitly. -/
def coneLegSheafAdjunction (i : I) :
    (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPullback AddCommGrpCat.{v}
        (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology ⊣
      (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology :=
  @Functor.sheafAdjunctionContinuous
    (D.obj (OrderDual.toDual i)).Etale inferInstance
    c.pt.Etale inferInstance
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) AddCommGrpCat.{v} inferInstance
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- Composite cone pullbacks identify with pullback along the composite projection. -/
def conePullbackCompIso {i j : I} (hij : i ≤ j) :
    transitionPullback D hij ⋙ conePullback D c j ≅ conePullback D c i :=
  let mapEq :
      c.π.app (OrderDual.toDual j) ≫
          OrderDualInverseSystem.transitionMap D hij =
        c.π.app (OrderDual.toDual i) :=
    c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))
  let siteIso :
      smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ⋙
          smallEtalePullback (c.π.app (OrderDual.toDual j)) ≅
        smallEtalePullback (c.π.app (OrderDual.toDual i)) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (c.π.app (OrderDual.toDual j)) (OrderDualInverseSystem.transitionMap D hij)).symm ≪≫
      eqToIso (congrArg smallEtalePullback mapEq)
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafAdjunctionContinuous
      AddCommGrpCat.{v} (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology)
    (coneLegSheafAdjunction D c j) (coneLegSheafAdjunction D c i)
    (@Functor.sheafPushforwardContinuousComp'
      (D.obj (OrderDual.toDual i)).Etale inferInstance
      (D.obj (OrderDual.toDual j)).Etale inferInstance
      c.pt.Etale inferInstance
      (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij))
      (smallEtalePullback (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback (c.π.app (OrderDual.toDual i))) siteIso
      AddCommGrpCat.{v} inferInstance
      (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology
      c.pt.smallEtaleTopology
      inferInstance
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i))))

omit [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
    [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
    [∀ {S T : Scheme.{u}} (f : T ⟶ S) (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}),
      (smallEtalePullback f).op.HasLeftKanExtension G]
    [Nonempty I] [IsDirected I (· ≤ ·)]
    [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]
    [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}] in
/-- The two canonical comparisons for a pair of transitions and a cone projection
agree, including reflexive transitions. -/
theorem conePullbackCompIso_assoc {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (G : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}) :
    (conePullbackCompIso D c (le_trans hij hjk)).inv.app G ≫
        (conePullback D c k).map ((transitionPullbackCompIso D hij hjk).inv.app G) =
      (conePullbackCompIso D c hij).inv.app G ≫
        (conePullbackCompIso D c hjk).inv.app ((transitionPullback D hij).obj G) := by
  exact PullbackCoherence.sheafComp_inv_app_assoc (hAdj := hAdj) AddCommGrpCat.{v}
    (OrderDualInverseSystem.transitionMap D hij)
    (OrderDualInverseSystem.transitionMap D hjk) (c.π.app (OrderDual.toDual k))
    (OrderDualInverseSystem.transitionMap D (le_trans hij hjk))
    (c.π.app (OrderDual.toDual j)) (c.π.app (OrderDual.toDual i))
    (transitionMap_comp_explicit D hij hjk).symm
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hjk)))
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij)))
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr (le_trans hij hjk)))) G

omit [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
    [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{v}]
    [∀ {S T : Scheme.{u}} (f : T ⟶ S) (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}),
      (smallEtalePullback f).op.HasLeftKanExtension G]
    [Nonempty I] [IsDirected I (· ≤ ·)]
    [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}]
    [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{v}] in
set_option backward.isDefEq.respectTransparency false in
/-- Composition law for the canonical inverse-image transition maps. -/
theorem inverseImageTransition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (conePullbackCompIso D c (le_trans hij hjk)).inv.app (F.obj i) ≫
        (conePullback D c k).map (F.transition (le_trans hij hjk)) =
      ((conePullbackCompIso D c hij).inv.app (F.obj i) ≫
        (conePullback D c j).map (F.transition hij)) ≫
      ((conePullbackCompIso D c hjk).inv.app (F.obj j) ≫
        (conePullback D c k).map (F.transition hjk)) := by
  have ht : F.transition (le_trans hij hjk) =
      (transitionPullbackCompIso D hij hjk).inv.app (F.obj i) ≫
        ((transitionPullback D hjk).map (F.transition hij) ≫ F.transition hjk) := by
    calc
      _ = (transitionPullbackCompIso D hij hjk).inv.app (F.obj i) ≫
          ((transitionPullbackCompIso D hij hjk).hom.app (F.obj i) ≫
            F.transition (le_trans hij hjk)) := by simp
      _ = _ := congrArg
        (fun f => (transitionPullbackCompIso D hij hjk).inv.app (F.obj i) ≫ f)
        (F.transition_comp hij hjk)
  rw [ht]
  simp only [Functor.map_comp, Category.assoc]
  have hc := congrArg
    (fun f => f ≫ (conePullback D c k).map
        ((transitionPullback D hjk).map (F.transition hij)) ≫
      (conePullback D c k).map (F.transition hjk))
    (conePullbackCompIso_assoc D c hij hjk (F.obj i))
  simp only [Category.assoc] at hc
  erw [hc]
  have hn := congrArg (fun f => f ≫ (conePullback D c k).map (F.transition hjk))
    ((conePullbackCompIso D c hjk).inv.naturality (F.transition hij))
  simp only [Functor.comp_map, Category.assoc] at hn
  erw [hn]

/-- The diagram of inverse images `f_i⁻¹ F_i`, retaining the original transitions and
adjoining genuine categorical identities. -/
def inverseImageDiagram :
    PreorderWithAdjoinedIdentities I ⥤ Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{v} :=
  PreorderWithAdjoinedIdentities.lift
    (fun i => (conePullback D c i).obj (F.obj i))
    (fun {i j} hij => (conePullbackCompIso D c hij).inv.app (F.obj i) ≫
      (conePullback D c j).map (F.transition hij))
    (fun hij hjk => inverseImageTransition_comp D c F hij hjk)

/-- The colimit sheaf `F = colim_i f_i⁻¹ F_i` on the small étale site of the limit. -/
def colimitInverseImage
    [HasColimit (inverseImageDiagram D c F)] :
    Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{v} :=
  colimit (inverseImageDiagram D c F)

/-- The canonical map `f_i⁻¹ F_i ⟶ colim_j f_j⁻¹ F_j`. -/
def colimitInverseImage_ι (i : I)
    [HasColimit (inverseImageDiagram D c F)] :
    (inverseImageDiagram D c F).obj i ⟶ colimitInverseImage D c F :=
  colimit.ι (inverseImageDiagram D c F) i

/-- The component of `colimitInverseImage_ι` is the colimit inclusion of the inverse-image
diagram. -/
theorem colimitInverseImage_ι_eq (i : I)
    [HasColimit (inverseImageDiagram D c F)] :
    colimitInverseImage_ι D c F i = colimit.ι (inverseImageDiagram D c F) i := rfl

end AlgebraicGeometry.Scheme.Etale

end

/-! Module coefficients in the universe of strict affine étale stages.
These constructions use only a cone, not an unproved limit-site equivalence. -/
noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.ModuleCoefficients

variable {I : Type u} [Preorder I]
variable (R : Type u) [Ring R]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [hAdj : ∀ {S T : Scheme.{u}} (f : T ⟶ S),
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} R)
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

/-- Pullback of module sheaves along a transition of an `OrderDual`-indexed inverse system. -/
abbrev transitionPullback {i j : I} (hij : i ≤ j) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology (ModuleCat.{u + 1} R) ⥤
      Sheaf (D.obj (OrderDual.toDual j)).smallEtaleTopology (ModuleCat.{u + 1} R) :=
  (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafPullback
    (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology

/-- Successive transition pullbacks are canonically isomorphic to pullback along the
composite transition. -/
def transitionPullbackCompIso {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    transitionPullback R D hij ⋙ transitionPullback R D hjk ≅
      transitionPullback R D (le_trans hij hjk) :=
  let mapEq :
      OrderDualInverseSystem.transitionMap D (le_trans hij hjk) =
        OrderDualInverseSystem.transitionMap D hjk ≫
          OrderDualInverseSystem.transitionMap D hij :=
    transitionMap_comp_explicit D hij hjk
  let siteIso :
      smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ⋙
          smallEtalePullback (OrderDualInverseSystem.transitionMap D hjk) ≅
        smallEtalePullback (OrderDualInverseSystem.transitionMap D (le_trans hij hjk)) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (OrderDualInverseSystem.transitionMap D hjk)
        (OrderDualInverseSystem.transitionMap D hij)).symm ≪≫
      eqToIso (congrArg smallEtalePullback mapEq.symm)
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafAdjunctionContinuous
      (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology)
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hjk)).sheafAdjunctionContinuous
      (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual j)).smallEtaleTopology (D.obj (OrderDual.toDual k)).smallEtaleTopology)
    ((smallEtalePullback
        (OrderDualInverseSystem.transitionMap D (le_trans hij hjk))).sheafAdjunctionContinuous
      (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual k)).smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso (ModuleCat.{u + 1} R)
      (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology
      (D.obj (OrderDual.toDual k)).smallEtaleTopology)

/-- A compatible system of module sheaves on the small étale sites of a directed inverse
system of schemes. -/
structure SheafSystem where
  /-- The module sheaf on the small étale site of the scheme at `i`. -/
  obj (i : I) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology (ModuleCat.{u + 1} R)
  /-- The transition from the pullback of the sheaf at `i` to the sheaf at `j`. -/
  transition {i j : I} (hij : i ≤ j) :
    (transitionPullback R D hij).obj (obj i) ⟶ obj j
  /-- Transition morphisms satisfy the three-index pullback cocycle law. -/
  transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (transitionPullbackCompIso R D hij hjk).hom.app (obj i) ≫
        transition (le_trans hij hjk) =
      (transitionPullback R D hjk).map (transition hij) ≫ transition hjk

variable (c : Cone D)
variable (F : SheafSystem R D)

/-- Pullback of module sheaves along a cone projection `f_i : X ⟶ X_i`. -/
def conePullback (i : I) :
    Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology (ModuleCat.{u + 1} R) ⥤
      Sheaf c.pt.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  @Functor.sheafPullback _ _ _ _
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) (ModuleCat.{u + 1} R) _
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- The small étale pushforward along a cone projection is a right adjoint. -/
instance coneLeg_sheafPushforward_isRightAdjoint (i : I) :
    ((smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology).IsRightAdjoint :=
  hAdj (c.π.app (OrderDual.toDual i))

/-- Sheaf adjunction along a cone projection, with continuity supplied explicitly. -/
def coneLegSheafAdjunction (i : I) :
    (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPullback (ModuleCat.{u + 1} R)
        (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology ⊣
      (smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology :=
  @Functor.sheafAdjunctionContinuous
    (D.obj (OrderDual.toDual i)).Etale inferInstance
    c.pt.Etale inferInstance
    (smallEtalePullback (c.π.app (OrderDual.toDual i))) (ModuleCat.{u + 1} R) inferInstance
    (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology
    (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i)))
    (hAdj (c.π.app (OrderDual.toDual i)))

/-- Composite cone pullbacks identify with pullback along the composite projection. -/
def conePullbackCompIso {i j : I} (hij : i ≤ j) :
    transitionPullback R D hij ⋙ conePullback R D c j ≅ conePullback R D c i :=
  let mapEq :
      c.π.app (OrderDual.toDual j) ≫
          OrderDualInverseSystem.transitionMap D hij =
        c.π.app (OrderDual.toDual i) :=
    c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))
  let siteIso :
      smallEtalePullback (OrderDualInverseSystem.transitionMap D hij) ⋙
          smallEtalePullback (c.π.app (OrderDual.toDual j)) ≅
        smallEtalePullback (c.π.app (OrderDual.toDual i)) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (c.π.app (OrderDual.toDual j)) (OrderDualInverseSystem.transitionMap D hij)).symm ≪≫
      eqToIso (congrArg smallEtalePullback mapEq)
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback (OrderDualInverseSystem.transitionMap D hij)).sheafAdjunctionContinuous
      (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology)
    (coneLegSheafAdjunction R D c j) (coneLegSheafAdjunction R D c i)
    (@Functor.sheafPushforwardContinuousComp'
      (D.obj (OrderDual.toDual i)).Etale inferInstance
      (D.obj (OrderDual.toDual j)).Etale inferInstance
      c.pt.Etale inferInstance
      (smallEtalePullback (OrderDualInverseSystem.transitionMap D hij))
      (smallEtalePullback (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback (c.π.app (OrderDual.toDual i))) siteIso
      (ModuleCat.{u + 1} R) inferInstance
      (D.obj (OrderDual.toDual i)).smallEtaleTopology (D.obj (OrderDual.toDual j)).smallEtaleTopology
      c.pt.smallEtaleTopology
      inferInstance
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual j)))
      (smallEtalePullback_isContinuous (c.π.app (OrderDual.toDual i))))

/-- The two canonical comparisons for a pair of transitions and a cone projection
agree, including reflexive transitions. -/
theorem conePullbackCompIso_assoc {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (G : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (conePullbackCompIso R D c (le_trans hij hjk)).inv.app G ≫
        (conePullback R D c k).map ((transitionPullbackCompIso R D hij hjk).inv.app G) =
      (conePullbackCompIso R D c hij).inv.app G ≫
        (conePullbackCompIso R D c hjk).inv.app ((transitionPullback R D hij).obj G) := by
  exact PullbackCoherence.sheafComp_inv_app_assoc (hAdj := hAdj) (ModuleCat.{u + 1} R)
    (OrderDualInverseSystem.transitionMap D hij)
    (OrderDualInverseSystem.transitionMap D hjk) (c.π.app (OrderDual.toDual k))
    (OrderDualInverseSystem.transitionMap D (le_trans hij hjk))
    (c.π.app (OrderDual.toDual j)) (c.π.app (OrderDual.toDual i))
    (transitionMap_comp_explicit D hij hjk).symm
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hjk)))
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij)))
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr (le_trans hij hjk)))) G

set_option backward.isDefEq.respectTransparency false in
/-- Composition law for the canonical inverse-image transition maps. -/
theorem inverseImageTransition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (conePullbackCompIso R D c (le_trans hij hjk)).inv.app (F.obj i) ≫
        (conePullback R D c k).map (F.transition (le_trans hij hjk)) =
      ((conePullbackCompIso R D c hij).inv.app (F.obj i) ≫
        (conePullback R D c j).map (F.transition hij)) ≫
      ((conePullbackCompIso R D c hjk).inv.app (F.obj j) ≫
        (conePullback R D c k).map (F.transition hjk)) := by
  have ht : F.transition (le_trans hij hjk) =
      (transitionPullbackCompIso R D hij hjk).inv.app (F.obj i) ≫
        ((transitionPullback R D hjk).map (F.transition hij) ≫ F.transition hjk) := by
    calc
      _ = (transitionPullbackCompIso R D hij hjk).inv.app (F.obj i) ≫
          ((transitionPullbackCompIso R D hij hjk).hom.app (F.obj i) ≫
            F.transition (le_trans hij hjk)) := by simp
      _ = _ := congrArg
        (fun f => (transitionPullbackCompIso R D hij hjk).inv.app (F.obj i) ≫ f)
        (F.transition_comp hij hjk)
  rw [ht]
  simp only [Functor.map_comp, Category.assoc]
  have hc := congrArg
    (fun f => f ≫ (conePullback R D c k).map
        ((transitionPullback R D hjk).map (F.transition hij)) ≫
      (conePullback R D c k).map (F.transition hjk))
    (conePullbackCompIso_assoc R D c hij hjk (F.obj i))
  simp only [Category.assoc] at hc
  erw [hc]
  have hn := congrArg (fun f => f ≫ (conePullback R D c k).map (F.transition hjk))
    ((conePullbackCompIso R D c hjk).inv.naturality (F.transition hij))
  simp only [Functor.comp_map, Category.assoc] at hn
  erw [hn]

/-- The diagram of inverse images `f_i⁻¹ F_i`, retaining the original transitions and
adjoining genuine categorical identities. -/
def inverseImageDiagram :
    PreorderWithAdjoinedIdentities I ⥤ Sheaf c.pt.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  PreorderWithAdjoinedIdentities.lift
    (fun i => (conePullback R D c i).obj (F.obj i))
    (fun {i j} hij => (conePullbackCompIso R D c hij).inv.app (F.obj i) ≫
      (conePullback R D c j).map (F.transition hij))
    (fun hij hjk => inverseImageTransition_comp R D c F hij hjk)

/-- The inverse-image diagram has the specified pullback at each stage. -/
theorem inverseImageDiagram_obj (i : I) :
    (inverseImageDiagram R D c F).obj i = (conePullback R D c i).obj (F.obj i) := rfl

/-- Original preorder transitions are sent to the canonical pullback comparison. -/
theorem inverseImageDiagram_map_transition {i j : I} (hij : i ≤ j) :
    (inverseImageDiagram R D c F).map
        (PreorderWithAdjoinedIdentities.transition hij) =
      (conePullbackCompIso R D c hij).inv.app (F.obj i) ≫
        (conePullback R D c j).map (F.transition hij) := rfl

/-- The colimit sheaf `F = colim_i f_i⁻¹ F_i` on the small étale site of the limit. -/
def colimitInverseImage
    [HasColimit (inverseImageDiagram R D c F)] :
    Sheaf c.pt.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  colimit (inverseImageDiagram R D c F)

/-- The canonical map `f_i⁻¹ F_i ⟶ colim_j f_j⁻¹ F_j`. -/
def colimitInverseImage_ι (i : I)
    [HasColimit (inverseImageDiagram R D c F)] :
    (inverseImageDiagram R D c F).obj i ⟶ colimitInverseImage R D c F :=
  colimit.ι (inverseImageDiagram R D c F) i

/-- The canonical stage map into the pushforward of the colimit sheaf:
the pullback adjunction unit followed by the colimit inclusion. -/
def colimitUnit (i : I) [HasColimit (inverseImageDiagram R D c F)] :
    F.obj i ⟶
      ((smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
        ((ModuleCat.{u + 1} R)) (D.obj (OrderDual.toDual i)).smallEtaleTopology
        c.pt.smallEtaleTopology).obj (colimitInverseImage R D c F) :=
  (coneLegSheafAdjunction R D c i).homEquiv _ _ (colimitInverseImage_ι R D c F i)

/-- The unit map is the adjoint of the specified colimit inclusion. -/
theorem colimitUnit_eq (i : I) [HasColimit (inverseImageDiagram R D c F)] :
    colimitUnit R D c F i =
      (coneLegSheafAdjunction R D c i).homEquiv _ _
        (colimit.ι (inverseImageDiagram R D c F) i) := rfl

/-- The map into the pushforward is exactly the adjunction unit followed by
pushforward of the colimit inclusion. -/
theorem colimitUnit_eq_unit (i : I) [HasColimit (inverseImageDiagram R D c F)] :
    colimitUnit R D c F i =
      (coneLegSheafAdjunction R D c i).unit.app (F.obj i) ≫
        ((smallEtalePullback (c.π.app (OrderDual.toDual i))).sheafPushforwardContinuous
          (ModuleCat.{u + 1} R) (D.obj (OrderDual.toDual i)).smallEtaleTopology
          c.pt.smallEtaleTopology).map (colimitInverseImage_ι R D c F i) :=
  (coneLegSheafAdjunction R D c i).homEquiv_unit _ _ _

end AlgebraicGeometry.Scheme.Etale.ModuleCoefficients

end
