module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Comparison.Forward.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Projection.Forward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing equivalences for explicit pseudo-pullback fibers

This file organizes the comparison between actual reindexing in a fibred pseudo-pullback and
componentwise reindexing in its categorical-pullback fiber model. The reusable owner is
`Fiber.reindex`; the selected-cleavage facade is defined separately from that owner.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v uX uY uS vX vY vS

namespace CategoryTheory

namespace BasedCategory.PseudoPullback

open BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

namespace Fiber.reindex

/-- The source functor for the reindexing comparison: first reindex an actual fiber of the
fibred pseudo-pullback, then identify the resulting fiber with its categorical-pullback model.
It needs only the displayed pseudo-pullback cleavage, not a Cartesian structure on the cospan. -/
noncomputable def source
    (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)
    (χP : (PseudoPullback F G).p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    Functor.Fiber (PseudoPullback F G).p U ⥤
      (F.fiberFunctor V) ⊡ (G.fiberFunctor V) :=
  χP.reindex f ⋙ Fiber.comparison F G V

/-- The target functor for the reindexing comparison: first identify an actual fiber with its
categorical-pullback model, then reindex componentwise in that model. Its three explicit
cleavages are exactly the data used to construct the componentwise reindexing functor. -/
noncomputable def target
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    Functor.Fiber (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U ⥤
      (F.fiberFunctor V) ⊡ (G.fiberFunctor V) :=
  (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U) ⋙
    BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS f

/-- After identifying actual pseudo-pullback fibers with their categorical-pullback models,
source and target reindexing have canonically isomorphic first projections. -/
@[stacks 0040 "first projection of actual-to-modeled pseudo-pullback reindexing"]
noncomputable def fstIso
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    source F.toBasedFunctor G.toBasedFunctor χP f ⋙ π₁ (F.fiberFunctor V) (G.fiberFunctor V) ≅
      target F G χX χY χS f ⋙ π₁ (F.fiberFunctor V) (G.fiberFunctor V) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (χP.reindex f)
      (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V) ≪≫
    (CartesianBasedFunctor.Reindex.natIso
      (cartesianFst.ofCleavage F G χX χY) χP χX f).symm ≪≫
    Functor.isoWhiskerRight
      (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).symm
      (χX.reindex f) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U)
      (BasedCategory.PseudoPullback.reindex.explicit.fst.iso F G χX χY χS f).symm ≪≫
    (Functor.associator _ _ _).symm

/-- After identifying actual pseudo-pullback fibers with their categorical-pullback models,
source and target reindexing have canonically isomorphic second projections. -/
@[stacks 0040 "second projection of actual-to-modeled pseudo-pullback reindexing"]
noncomputable def sndIso
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    source F.toBasedFunctor G.toBasedFunctor χP f ⋙ π₂ (F.fiberFunctor V) (G.fiberFunctor V) ≅
      target F G χX χY χS f ⋙ π₂ (F.fiberFunctor V) (G.fiberFunctor V) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (χP.reindex f)
      (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V) ≪≫
    (CartesianBasedFunctor.Reindex.natIso
      (cartesianSnd.ofCleavage F G χX χY) χP χY f).symm ≪≫
    Functor.isoWhiskerRight
      (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).symm
      (χY.reindex f) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U)
      (BasedCategory.PseudoPullback.reindex.explicit.snd.iso F G χX χY χS f).symm ≪≫
    (Functor.associator _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem fstIso_hom_app
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (fstIso F G χP χX χY χS f).hom.app P =
      (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso (cartesianFst.ofCleavage F G χX χY)
        χP χX f).inv.app P ≫
      (χX.reindex f).map
        ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P) := by
  simp only [fstIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  change (𝟙 _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem sndIso_hom_app
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (sndIso F G χP χX χY χS f).hom.app P =
      (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso (cartesianSnd.ofCleavage F G χX χY)
        χP χY f).inv.app P ≫
      (χY.reindex f).map
        ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P) := by
  simp only [sndIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  change (𝟙 _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_hom_total
    (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) {U : C}
    (P : Functor.Fiber (PseudoPullback F G).p U) :
    F.toFunctor.map ((Fiber.comparison.fstIso F G U).hom.app P).1 ≫
        (comparisonIsoApp P.1).hom =
      ((Fiber.comparison F G U).obj P).iso.hom.1 ≫
        G.toFunctor.map ((Fiber.comparison.sndIso F G U).hom.app P).1 := by
  rcases P with ⟨P, hP⟩
  cases hP
  change F.toFunctor.map (𝟙 _) ≫ _ = _ ≫ G.toFunctor.map (𝟙 _)
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_inv_total
    (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) {U : C}
    (P : Functor.Fiber (PseudoPullback F G).p U) :
    F.toFunctor.map ((Fiber.comparison.fstIso F G U).inv.app P).1 ≫
        ((Fiber.comparison F G U).obj P).iso.hom.1 =
      (comparisonIsoApp P.1).hom ≫
        G.toFunctor.map ((Fiber.comparison.sndIso F G U).inv.app P).1 := by
  rcases P with ⟨P, hP⟩
  cases hP
  change F.toFunctor.map (𝟙 _) ≫ _ = _ ≫ G.toFunctor.map (𝟙 _)
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem fstIso_hom_fac
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((fstIso F G χP χX χY χS f).hom.app P).1 ≫
        χX.cartesianHom f ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).fst =
      ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P)).1 ≫
      fstMap (χP.cartesianHom f P) ≫
      ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1 := by
  rw [fstIso_hom_app]
  change (_ ≫ (CartesianBasedFunctor.Reindex.mapIso
      (cartesianFst.ofCleavage F G χX χY) χP χX f P).inv.1 ≫
      ((χX.reindex f).map
        ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P)).1) ≫ _ = _
  simp only [Category.assoc]
  erw [Functor.Cleavage.reindex.map_fac]
  have h := congrArg (fun k =>
      ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P)).1 ≫ k ≫
      ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1)
      (CartesianBasedFunctor.Reindex.mapIso.inv.fac
        (cartesianFst.ofCleavage F G χX χY) χP χX f P)
  simp only [Category.assoc] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem sndIso_hom_fac
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((sndIso F G χP χX χY χS f).hom.app P).1 ≫
        χY.cartesianHom f ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).snd =
      ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P)).1 ≫
      sndMap (χP.cartesianHom f P) ≫
      ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1 := by
  rw [sndIso_hom_app]
  change (_ ≫ (CartesianBasedFunctor.Reindex.mapIso
      (cartesianSnd.ofCleavage F G χX χY) χP χY f P).inv.1 ≫
      ((χY.reindex f).map
        ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P)).1) ≫ _ = _
  simp only [Category.assoc]
  erw [Functor.Cleavage.reindex.map_fac]
  have h := congrArg (fun k =>
      ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P)).1 ≫ k ≫
      ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1)
      (CartesianBasedFunctor.Reindex.mapIso.inv.fac
        (cartesianSnd.ofCleavage F G χX χY) χP χY f P)
  simp only [Category.assoc] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem target_iso_fac
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (Q : (F.fiberFunctor U) ⊡ (G.fiberFunctor U)) :
    ((BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS f).obj Q).iso.hom.1 ≫
        G.toFunctor.map (χY.cartesianHom f Q.snd) =
      F.toFunctor.map (χX.cartesianHom f Q.fst) ≫ Q.iso.hom.1 := by
  have h := Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.Pullback.Reindex.functor.obj.iso.hom
    (CartesianBasedFunctor.Indexed.explicit.functor F χX χS)
    (CartesianBasedFunctor.Indexed.explicit.functor G χY χS) f Q
  change ((BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS f).obj Q).iso.hom =
    (CartesianBasedFunctor.Reindex.mapIso F χX χS f Q.fst).inv ≫
      (χS.reindex f).map Q.iso.hom ≫
      (CartesianBasedFunctor.Reindex.mapIso G χY χS f Q.snd).hom at h
  change ((BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS f).obj Q).iso.hom.1 ≫ _ = _
  rw [congrArg Subtype.val h]
  change (_ ≫ _ ≫ (CartesianBasedFunctor.Reindex.mapIso G χY χS f Q.snd).hom.1) ≫ _ = _
  rw [Category.assoc, Category.assoc, CartesianBasedFunctor.Reindex.mapIso.hom.fac]
  rw [Functor.Cleavage.reindex.map_fac]
  rw [← Category.assoc, CartesianBasedFunctor.Reindex.mapIso.inv.fac]


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first- and second-projection comparisons are compatible with the structural
isomorphism of the categorical-pullback model. -/
theorem coherence
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    Functor.whiskerRight (fstIso F G χP χX χY χS f).hom
        (F.fiberFunctor V) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (target F G χX χY χS f)
          (CatCommSq.iso
            (π₁ (F.fiberFunctor V) (G.fiberFunctor V))
            (π₂ (F.fiberFunctor V) (G.fiberFunctor V))
            (F.fiberFunctor V) (G.fiberFunctor V)).hom ≫
        (Functor.associator _ _ _).inv =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (source F.toBasedFunctor G.toBasedFunctor χP f)
          (CatCommSq.iso
            (π₁ (F.fiberFunctor V) (G.fiberFunctor V))
            (π₂ (F.fiberFunctor V) (G.fiberFunctor V))
            (F.fiberFunctor V) (G.fiberFunctor V)).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (sndIso F G χP χX χY χS f).hom
          (G.fiberFunctor V) := by
  apply NatTrans.ext
  funext P
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  let Q := (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P
  let R := (Fiber.comparison F.toBasedFunctor G.toBasedFunctor V).obj ((χP.reindex f).obj P)
  let T := (BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS f).obj Q
  let kx := (fstIso F G χP χX χY χS f).hom.app P
  let ky := (sndIso F G χP χX χY χS f).hom.app P
  change (F.fiberFunctor V).map kx ≫ T.iso.hom =
    R.iso.hom ≫ (G.fiberFunctor V).map ky
  letI := ((F.fiberFunctor V).map kx ≫ T.iso.hom).2
  letI := (R.iso.hom ≫ (G.fiberFunctor V).map ky).2
  let cy := χY.cartesianHom f Q.snd
  let cx := χX.cartesianHom f Q.fst
  letI : Y.p.IsStronglyCartesian f cy := (χY.reindexLift f Q.snd).isStronglyCartesian
  letI : S.p.IsStronglyCartesian f (G.toFunctor.map cy) :=
    CartesianBasedFunctor.Map.stronglyCartesianOfLift G f cy inferInstance
  apply Functor.Fiber.hom_ext
  apply Functor.IsStronglyCartesian.ext S.p f (G.toFunctor.map cy) (𝟙 V)
  let ax := ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
    ((χP.reindex f).obj P)).1
  let bx := ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1
  let by' := ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P).1
  let a := fstMap (χP.cartesianHom f P)
  let b := sndMap (χP.cartesianHom f P)
  have hcomm : F.toFunctor.map a ≫ (comparisonIsoApp P.1).hom =
      (comparisonIsoApp ((χP.reindex f).obj P).1).hom ≫ G.toFunctor.map b :=
    comparisonIsoApp.naturality F.toBasedFunctor G.toBasedFunctor (χP.cartesianHom f P)
  change (F.toFunctor.map kx.1 ≫ T.iso.hom.1) ≫ G.toFunctor.map cy =
    (R.iso.hom.1 ≫ G.toFunctor.map ky.1) ≫ G.toFunctor.map cy
  calc
    (F.toFunctor.map kx.1 ≫ T.iso.hom.1) ≫ G.toFunctor.map cy =
        F.toFunctor.map (kx.1 ≫ cx) ≫ Q.iso.hom.1 := by
      rw [Category.assoc, target_iso_fac F G χX χY χS f Q,
        Functor.map_comp, Category.assoc]
    _ = (F.toFunctor.map ax ≫ F.toFunctor.map a ≫ F.toFunctor.map bx) ≫ Q.iso.hom.1 := by
      rw [fstIso_hom_fac F G χP χX χY χS f P, Functor.map_comp, Functor.map_comp]
    _ = F.toFunctor.map ax ≫ (F.toFunctor.map a ≫ (comparisonIsoApp P.1).hom) ≫
        G.toFunctor.map by' := by
      simp only [Category.assoc]
      rw [comparison_inv_total F.toBasedFunctor G.toBasedFunctor P]
    _ = (F.toFunctor.map ax ≫ (comparisonIsoApp ((χP.reindex f).obj P).1).hom) ≫
        G.toFunctor.map b ≫ G.toFunctor.map by' := by
      rw [hcomm]
      simp only [Category.assoc]
    _ = R.iso.hom.1 ≫ G.toFunctor.map (ky.1 ≫ cy) := by
      rw [comparison_hom_total F.toBasedFunctor G.toBasedFunctor ((χP.reindex f).obj P)]
      rw [sndIso_hom_fac F G χP χX χY χS f P, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rfl
    _ = (R.iso.hom.1 ≫ G.toFunctor.map ky.1) ≫ G.toFunctor.map cy := by
      rw [Functor.map_comp, Category.assoc]

/-- The naturality isomorphism identifying actual pseudo-pullback reindexing with
componentwise reindexing in its categorical-pullback fiber model. -/
@[stacks 0040 "actual-to-modeled pseudo-pullback fiber reindexing comparison"]
noncomputable def iso
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    source F.toBasedFunctor G.toBasedFunctor χP f ≅ target F G χX χY χS f :=
  CategoricalPullback.mkNatIso
    (fstIso F G χP χX χY χS f)
    (sndIso F G χP χX χY χS f)
    (coherence F G χP χX χY χS f)

namespace iso

/-- The first component of the forward source-to-target reindexing comparison. -/
@[simp]
theorem hom.fst
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((iso F G χP χX χY χS f).hom.app P).fst =
      (fstIso F G χP χX χY χS f).hom.app P := by
  rfl

/-- The second component of the forward source-to-target reindexing comparison. -/
@[simp]
theorem hom.snd
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((iso F G χP χX χY χS f).hom.app P).snd =
      (sndIso F G χP χX χY χS f).hom.app P := by
  rfl

/-- The first component of the inverse target-to-source reindexing comparison. -/
@[simp]
theorem inv.fst
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((iso F G χP χX χY χS f).inv.app P).fst =
      (fstIso F G χP χX χY χS f).inv.app P := by
  rfl

/-- The second component of the inverse target-to-source reindexing comparison. -/
@[simp]
theorem inv.snd
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    ((iso F G χP χX χY χS f).inv.app P).snd =
      (sndIso F G χP χX χY χS f).inv.app P := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the forward reindexing comparison with composition of base arrows. -/
theorem mapComp.hom
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (iso F G χP χX χY χS (g ≫ f)).hom.app P ≫
        (BasedCategory.PseudoPullback.reindex.explicit.mapCompIso F G χX χY χS f g).hom.app
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) =
      (Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
          (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom ≫
        (iso F G χP χX χY χS g).hom.app ((χP.reindex f).obj P) ≫
        (BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS g).map
          ((iso F G χP χX χY χS f).hom.app P) := by
  apply CategoricalPullback.hom_ext
  · change (fstIso F G χP χX χY χS (g ≫ f)).hom.app P ≫
        (Functor.Cleavage.Reindex.compIsoApp χX f g
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).fst).hom =
      ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
        (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom).fst ≫
      (fstIso F G χP χX χY χS g).hom.app ((χP.reindex f).obj P) ≫
      (χX.reindex g).map ((fstIso F G χP χX χY χS f).hom.app P)
    rw [fstIso_hom_app, fstIso_hom_app, fstIso_hom_app]
    let A := Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U
    let B := Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V
    let D := Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor W
    let K := cartesianFst.ofCleavage F G χX χY
    have hM := CartesianBasedFunctor.Indexed.explicit.naturalityIso.comp.hom K χP χX f g P
    have hComp : χX.toPseudofunctor.mapCompOp' ((𝟭 C).map f) ((𝟭 C).map g)
        ((𝟭 C).map (g ≫ f)) ((𝟭 C).map_comp g f).symm =
        χX.toPseudofunctor.mapCompOp f g :=
      χX.toPseudofunctor.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
    rw [hComp] at hM
    change (CartesianBasedFunctor.Reindex.natIso K χP χX (g ≫ f)).inv.app P ≫
        (Functor.Cleavage.Reindex.compIsoApp χX f g ((K.fiberFunctor U).obj P)).hom =
      (K.fiberFunctor W).map (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom ≫
        (CartesianBasedFunctor.Reindex.natIso K χP χX g).inv.app ((χP.reindex f).obj P) ≫
        (χX.reindex g).map ((CartesianBasedFunctor.Reindex.natIso K χP χX f).inv.app P) at hM
    change (D.hom.app _ ≫ _ ≫ (χX.reindex (g ≫ f)).map (A.inv.app P)) ≫ _ =
      _ ≫ (D.hom.app _ ≫ _ ≫ (χX.reindex g).map (B.inv.app _)) ≫
        (χX.reindex g).map (B.hom.app _ ≫ _ ≫ (χX.reindex f).map (A.inv.app P))
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [Functor.map_id, Category.id_comp]
    erw [Functor.Cleavage.Reindex.compIsoApp.hom.naturality]
    erw [← Category.assoc _ _ ((χX.reindex g).map ((χX.reindex f).map (A.inv.app P))), hM]
    simp only [← Category.assoc]
    erw [D.hom.naturality]
    rfl
  · change (sndIso F G χP χX χY χS (g ≫ f)).hom.app P ≫
        (Functor.Cleavage.Reindex.compIsoApp χY f g
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).snd).hom =
      ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
        (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom).snd ≫
      (sndIso F G χP χX χY χS g).hom.app ((χP.reindex f).obj P) ≫
      (χY.reindex g).map ((sndIso F G χP χX χY χS f).hom.app P)
    rw [sndIso_hom_app, sndIso_hom_app, sndIso_hom_app]
    let A := Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U
    let B := Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V
    let D := Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor W
    let K := cartesianSnd.ofCleavage F G χX χY
    have hM := CartesianBasedFunctor.Indexed.explicit.naturalityIso.comp.hom K χP χY f g P
    have hComp : χY.toPseudofunctor.mapCompOp' ((𝟭 C).map f) ((𝟭 C).map g)
        ((𝟭 C).map (g ≫ f)) ((𝟭 C).map_comp g f).symm =
        χY.toPseudofunctor.mapCompOp f g :=
      χY.toPseudofunctor.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
    rw [hComp] at hM
    change (CartesianBasedFunctor.Reindex.natIso K χP χY (g ≫ f)).inv.app P ≫
        (Functor.Cleavage.Reindex.compIsoApp χY f g ((K.fiberFunctor U).obj P)).hom =
      (K.fiberFunctor W).map (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom ≫
        (CartesianBasedFunctor.Reindex.natIso K χP χY g).inv.app ((χP.reindex f).obj P) ≫
        (χY.reindex g).map ((CartesianBasedFunctor.Reindex.natIso K χP χY f).inv.app P) at hM
    change (D.hom.app _ ≫ _ ≫ (χY.reindex (g ≫ f)).map (A.inv.app P)) ≫ _ =
      _ ≫ (D.hom.app _ ≫ _ ≫ (χY.reindex g).map (B.inv.app _)) ≫
        (χY.reindex g).map (B.hom.app _ ≫ _ ≫ (χY.reindex f).map (A.inv.app P))
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [Functor.map_id, Category.id_comp]
    erw [Functor.Cleavage.Reindex.compIsoApp.hom.naturality]
    erw [← Category.assoc _ _ ((χY.reindex g).map ((χY.reindex f).map (A.inv.app P))), hM]
    simp only [← Category.assoc]
    erw [D.hom.naturality]
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the inverse reindexing comparison with composition of base arrows. -/
theorem mapComp.inv
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (BasedCategory.PseudoPullback.reindex.explicit.mapCompIso F G χX χY χS f g).inv.app
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) ≫
        (iso F G χP χX χY χS (g ≫ f)).inv.app P =
      (BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS g).map
          ((iso F G χP χX χY χS f).inv.app P) ≫
        (iso F G χP χX χY χS g).inv.app ((χP.reindex f).obj P) ≫
        (Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
          (Functor.Cleavage.Reindex.compIsoApp χP f g P).inv := by
  let a := (iso F G χP χX χY χS (g ≫ f)).app P
  let b := (BasedCategory.PseudoPullback.reindex.explicit.mapCompIso
    F G χX χY χS f g).app
      ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P)
  let c := (Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).mapIso
    (Functor.Cleavage.Reindex.compIsoApp χP f g P)
  let d := (iso F G χP χX χY χS g).app ((χP.reindex f).obj P)
  let e := (BasedCategory.PseudoPullback.reindex.explicit.functor
    F G χX χY χS g).mapIso ((iso F G χP χX χY χS f).app P)
  have h : a ≪≫ b = c ≪≫ d ≪≫ e := by
    apply Iso.ext
    exact mapComp.hom F G χP χX χY χS f g P
  have hi := congrArg Iso.inv h
  simpa [a, b, c, d, e, Iso.trans_inv, Category.assoc] using hi

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the forward reindexing comparison with identity reindexing. -/
theorem mapId.hom
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U : C}
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
          (Functor.Cleavage.Reindex.idIsoApp χP U P).hom ≫
        (iso F G χP χX χY χS (𝟙 U)).hom.app P =
      (BasedCategory.PseudoPullback.reindex.explicit.idIso F G χX χY χS U).hom.app
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) := by
  apply CategoricalPullback.hom_ext
  · change ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
        (Functor.Cleavage.Reindex.idIsoApp χP U P).hom).fst ≫
        (fstIso F G χP χX χY χS (𝟙 U)).hom.app P =
      (Functor.Cleavage.Reindex.idIsoApp χX U
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).fst).hom
    rw [fstIso_hom_app]
    let A := Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U
    let K := cartesianFst.ofCleavage F G χX χY
    have hM := CartesianBasedFunctor.Indexed.explicit.naturalityIso.id.hom K χP χX U P
    have hId : χX.toPseudofunctor.mapIdOp' ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U) = χX.toPseudofunctor.mapIdOp U :=
      χX.toPseudofunctor.mapId'_eq_mapId (LocallyDiscrete.mk (Opposite.op U))
    rw [hId] at hM
    change (K.fiberFunctor U).map (Functor.Cleavage.Reindex.idIsoApp χP U P).hom ≫
        (CartesianBasedFunctor.Reindex.natIso K χP χX (𝟙 U)).inv.app P =
      (Functor.Cleavage.Reindex.idIsoApp χX U ((K.fiberFunctor U).obj P)).hom at hM
    change _ ≫ (A.hom.app _ ≫ _ ≫ (χX.reindex (𝟙 U)).map (A.inv.app P)) = _
    simp only [← Category.assoc]
    erw [A.hom.naturality, Category.assoc (A.hom.app P), hM, Category.assoc,
      ← Functor.Cleavage.Reindex.idIsoApp.hom.naturality]
    simp only [← Category.assoc, Iso.hom_inv_id_app]
    erw [Category.id_comp]
    rfl
  · change ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
        (Functor.Cleavage.Reindex.idIsoApp χP U P).hom).snd ≫
        (sndIso F G χP χX χY χS (𝟙 U)).hom.app P =
      (Functor.Cleavage.Reindex.idIsoApp χY U
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P).snd).hom
    rw [sndIso_hom_app]
    let A := Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U
    let K := cartesianSnd.ofCleavage F G χX χY
    have hM := CartesianBasedFunctor.Indexed.explicit.naturalityIso.id.hom K χP χY U P
    have hId : χY.toPseudofunctor.mapIdOp' ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U) = χY.toPseudofunctor.mapIdOp U :=
      χY.toPseudofunctor.mapId'_eq_mapId (LocallyDiscrete.mk (Opposite.op U))
    rw [hId] at hM
    change (K.fiberFunctor U).map (Functor.Cleavage.Reindex.idIsoApp χP U P).hom ≫
        (CartesianBasedFunctor.Reindex.natIso K χP χY (𝟙 U)).inv.app P =
      (Functor.Cleavage.Reindex.idIsoApp χY U ((K.fiberFunctor U).obj P)).hom at hM
    change _ ≫ (A.hom.app _ ≫ _ ≫ (χY.reindex (𝟙 U)).map (A.inv.app P)) = _
    simp only [← Category.assoc]
    erw [A.hom.naturality, Category.assoc (A.hom.app P), hM, Category.assoc,
      ← Functor.Cleavage.Reindex.idIsoApp.hom.naturality]
    simp only [← Category.assoc, Iso.hom_inv_id_app]
    erw [Category.id_comp]
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the inverse reindexing comparison with identity reindexing. -/
theorem mapId.inv
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U : C}
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (BasedCategory.PseudoPullback.reindex.explicit.idIso F G χX χY χS U).inv.app
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) =
      (iso F G χP χX χY χS (𝟙 U)).inv.app P ≫
        (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
          (Functor.Cleavage.Reindex.idIsoApp χP U P).inv := by
  let a := (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).mapIso
    (Functor.Cleavage.Reindex.idIsoApp χP U P)
  let b := (iso F G χP χX χY χS (𝟙 U)).app P
  let c := (BasedCategory.PseudoPullback.reindex.explicit.idIso
    F G χX χY χS U).app
      ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P)
  have h : a ≪≫ b = c := by
    apply Iso.ext
    exact mapId.hom F G χP χX χY χS P
  have hi := congrArg Iso.inv h
  simpa [a, b, c, Iso.trans_inv] using hi.symm

end iso

end Fiber.reindex

end BasedCategory.PseudoPullback

end CategoryTheory
