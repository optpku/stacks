module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Reindex.Explicit.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Equivalence

import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe u v uX uY uS vX vY vS

namespace CategoryTheory

namespace BasedCategory.PseudoPullback.Fiber.reindex.indexed

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/-- Identity coherence for the indexed equivalence between actual pseudo-pullback fibers and
their categorical-pullback models. -/
theorem functor.naturality.id
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U : C}
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
          ((χP.toPseudofunctor.mapIdOp U).inv.toNatTrans.app P) ≫
        (Fiber.reindex.iso F G χP χX χY χS (𝟙 U)).hom.app P =
      ((BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapIdOp'
        ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U)).inv.toNatTrans.app
          ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) := by
  have h :
      (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapIdOp'
          ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U)) ((𝟭 C).map_id U) =
        (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapIdOp U := by
    exact (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapId'_eq_mapId
      (LocallyDiscrete.mk (Opposite.op U))
  rw [h]
  change (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).map
      (Functor.Cleavage.Reindex.idIsoApp χP U P).hom ≫
        (Fiber.reindex.iso F G χP χX χY χS (𝟙 U)).hom.app P =
      (BasedCategory.PseudoPullback.reindex.explicit.idIso F G χX χY χS U).hom.app
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P)
  exact Fiber.reindex.iso.mapId.hom F G χP χX χY χS P

/-- Composition coherence for the indexed equivalence between actual pseudo-pullback fibers
and their categorical-pullback models. -/
theorem functor.naturality.comp
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (Fiber.reindex.iso F G χP χX χY χS (g ≫ f)).hom.app P ≫
        ((BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapCompOp'
          ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
          ((𝟭 C).map_comp g f).symm).hom.toNatTrans.app
            ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) =
      (Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
          ((χP.toPseudofunctor.mapCompOp f g).hom.toNatTrans.app P) ≫
        (Fiber.reindex.iso F G χP χX χY χS g).hom.app
          ((χP.toPseudofunctor.map f.op.toLoc).toFunctor.obj P) ≫
        ((BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).map
          ((𝟭 C).map g).op.toLoc).toFunctor.map
            ((Fiber.reindex.iso F G χP χX χY χS f).hom.app P) := by
  have h :
      (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapCompOp'
          ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
          ((𝟭 C).map_comp g f).symm =
        (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapCompOp f g := by
    exact (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS).mapComp'_eq_mapComp
      f.op.toLoc g.op.toLoc
  rw [h]
  change (Fiber.reindex.iso F G χP χX χY χS (g ≫ f)).hom.app P ≫
      (BasedCategory.PseudoPullback.reindex.explicit.mapCompIso F G χX χY χS f g).hom.app
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) =
    (Fiber.comparison F.toBasedFunctor G.toBasedFunctor W).map
        (Functor.Cleavage.Reindex.compIsoApp χP f g P).hom ≫
      (Fiber.reindex.iso F G χP χX χY χS g).hom.app
        ((χP.reindex f).obj P) ≫
      (BasedCategory.PseudoPullback.reindex.explicit.functor F G χX χY χS g).map
        ((Fiber.reindex.iso F G χP χX χY χS f).hom.app P)
  exact Fiber.reindex.iso.mapComp.hom F G χP χX χY χS f g P

/-- The comparison functors from actual pseudo-pullback fibers to the categorical-pullback
models, each an equivalence, form a coherent indexed functor over `𝟭 C`. -/
@[stacks 0040 "indexed equivalence for pseudo-pullback fibers"]
noncomputable def functor
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage) :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C)
      χP.toPseudofunctor (BasedCategory.PseudoPullback.reindex.explicit.pseudofunctor F G χX χY χS) where
  app U := (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U)
  naturality f := Fiber.reindex.iso F G χP χX χY χS f
  naturality_id _ P :=
    functor.naturality.id F G χP χX χY χS P
  naturality_comp f g P :=
    functor.naturality.comp F G χP χX χY χS f g P

/-- Components of the actual-to-modeled indexed functor are the canonical comparison functors;
each component is an equivalence. -/
@[simp]
theorem functor.app
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage) (U : C) :
    (functor F G χP χX χY χS).app U =
      (Fiber.comparison F.toBasedFunctor G.toBasedFunctor U) := rfl

/-- Naturality of the actual-to-modeled indexed functor is the canonical reindexing
comparison. -/
@[simp]
theorem functor.naturality
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    (functor F G χP χX χY χS).naturality f =
      Fiber.reindex.iso F G χP χX χY χS f := rfl

/-- Transport of a morphism between two restrictions through the actual-to-modeled indexed
functor is conjugation by its two reindexing comparisons. -/
@[simp]
theorem functor.mapHom
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U₁}
    {Q : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U₂}
    (φ : (χP.reindex f₁).obj P ⟶ (χP.reindex f₂).obj Q) :
    (functor F G χP χX χY χS).mapHom f₁ f₂ φ =
      (Fiber.reindex.iso F G χP χX χY χS f₁).inv.app P ≫
        (Fiber.comparison F.toBasedFunctor G.toBasedFunctor V).map φ ≫
        (Fiber.reindex.iso F G χP χX χY χS f₂).hom.app Q := rfl

/-- The indexed comparison from actual pseudo-pullback fibers to their categorical-pullback
models is an equivalence on every fiber. -/
instance functor.isFiberwiseEquivalence
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage) :
    (functor F G χP χX χY χS).FiberwiseEquivalence := by
  refine ⟨fun U ↦ ?_⟩
  exact Fiber.comparison.isEquivalence F.toBasedFunctor G.toBasedFunctor

namespace fst

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with reindexing of the componentwise identification between the first
projection of the modeled fiber equivalence and the actual first projection. -/
theorem naturality
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (((functor F G χP χX χY χS).comp
          (BasedCategory.PseudoPullback.reindex.explicit.fst.indexedFunctor F G χX χY χS)).naturality f).hom.app P ≫
        (χX.toPseudofunctor.map ((𝟭 C).map f).op.toLoc).toFunctor.map
          ((Fiber.comparison.fstIso
            F.toBasedFunctor G.toBasedFunctor U).hom.app P) =
      (Fiber.comparison.fstIso
          F.toBasedFunctor G.toBasedFunctor V).hom.app
            ((χP.toPseudofunctor.map f.op.toLoc).toFunctor.obj P) ≫
        ((CartesianBasedFunctor.Indexed.explicit.functor
          (cartesianFst.ofCleavage F G χX χY) χP χX).naturality f).hom.app P := by
  change (Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.compNaturality
      (functor F G χP χX χY χS)
      (BasedCategory.PseudoPullback.reindex.explicit.fst.indexedFunctor F G χX χY χS)
      f).hom.app P ≫ _ = _
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.compNaturality,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  change (𝟙 _ ≫ (Fiber.reindex.fstIso F G χP χX χY χS f).hom.app P ≫ 𝟙 _ ≫
      (BasedCategory.PseudoPullback.reindex.explicit.fst.iso F G χX χY χS f).hom.app
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) ≫ 𝟙 _) ≫
        (χX.reindex f).map
          ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).hom.app P) =
      (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
          ((χP.reindex f).obj P) ≫
        (CartesianBasedFunctor.Reindex.natIso
          (cartesianFst.ofCleavage F G χX χY) χP χX f).inv.app P
  simp only [Category.id_comp, Category.comp_id]
  simp only [Fiber.reindex.fstIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app]
  change (𝟙 _ ≫
      (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso
        (cartesianFst.ofCleavage F G χX χY) χP χX f).inv.app P ≫
      (χX.reindex f).map
        ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).inv.app P) ≫
      𝟙 _ ≫ (χX.reindex f).map
        ((Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor U).hom.app P)) =
    (Fiber.comparison.fstIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso
        (cartesianFst.ofCleavage F G χX χY) χP χX f).inv.app P
  simp only [Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
  -- The projection presents its target as `BasedCategory.ofFunctor X.p`.
  erw [(χX.reindex f).map_id, Category.comp_id]

/-- The first projection of the modeled fiber equivalence agrees, as an indexed functor, with
the actual first projection of the fibred pseudo-pullback. -/
@[stacks 0040 "indexed first-projection compatibility for pseudo-pullback fibers"]
noncomputable def iso
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage) :
    (functor F G χP χX χY χS).comp
        (BasedCategory.PseudoPullback.reindex.explicit.fst.indexedFunctor F G χX χY χS) ≅
      CartesianBasedFunctor.Indexed.explicit.functor
        (cartesianFst.ofCleavage F G χX χY) χP χX :=
  Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mkIso
    (fun U ↦ Fiber.comparison.fstIso
      F.toBasedFunctor G.toBasedFunctor U)
    (fun f P ↦ naturality
      F G χP χX χY χS f P)

/-- Components of the indexed first-projection comparison are the canonical first-projection
identifications of the fiber equivalences. -/
@[simp]
theorem iso.app
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    (U : C) :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.isoApp
        (iso F G χP χX χY χS) U =
      Fiber.comparison.fstIso
        F.toBasedFunctor G.toBasedFunctor U := by
  apply Iso.ext
  rfl

end fst

namespace snd

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with reindexing of the componentwise identification between the second
projection of the modeled fiber equivalence and the actual second projection. -/
theorem naturality
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    {U V : C} (f : V ⟶ U)
    (P : Functor.Fiber
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p U) :
    (((functor F G χP χX χY χS).comp
          (BasedCategory.PseudoPullback.reindex.explicit.snd.indexedFunctor F G χX χY χS)).naturality f).hom.app P ≫
        (χY.toPseudofunctor.map ((𝟭 C).map f).op.toLoc).toFunctor.map
          ((Fiber.comparison.sndIso
            F.toBasedFunctor G.toBasedFunctor U).hom.app P) =
      (Fiber.comparison.sndIso
          F.toBasedFunctor G.toBasedFunctor V).hom.app
            ((χP.toPseudofunctor.map f.op.toLoc).toFunctor.obj P) ≫
        ((CartesianBasedFunctor.Indexed.explicit.functor
          (cartesianSnd.ofCleavage F G χX χY) χP χY).naturality f).hom.app P := by
  change (Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.compNaturality
      (functor F G χP χX χY χS)
      (BasedCategory.PseudoPullback.reindex.explicit.snd.indexedFunctor F G χX χY χS)
      f).hom.app P ≫ _ = _
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.compNaturality,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  change (𝟙 _ ≫ (Fiber.reindex.sndIso F G χP χX χY χS f).hom.app P ≫ 𝟙 _ ≫
      (BasedCategory.PseudoPullback.reindex.explicit.snd.iso F G χX χY χS f).hom.app
        ((Fiber.comparison F.toBasedFunctor G.toBasedFunctor U).obj P) ≫ 𝟙 _) ≫
        (χY.reindex f).map
          ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).hom.app P) =
      (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
          ((χP.reindex f).obj P) ≫
        (CartesianBasedFunctor.Reindex.natIso
          (cartesianSnd.ofCleavage F G χX χY) χP χY f).inv.app P
  simp only [Category.id_comp, Category.comp_id]
  simp only [Fiber.reindex.sndIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app]
  change (𝟙 _ ≫
      (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso
        (cartesianSnd.ofCleavage F G χX χY) χP χY f).inv.app P ≫
      (χY.reindex f).map
        ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).inv.app P) ≫
      𝟙 _ ≫ (χY.reindex f).map
        ((Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor U).hom.app P)) =
    (Fiber.comparison.sndIso F.toBasedFunctor G.toBasedFunctor V).hom.app
        ((χP.reindex f).obj P) ≫
      (CartesianBasedFunctor.Reindex.natIso
        (cartesianSnd.ofCleavage F G χX χY) χP χY f).inv.app P
  simp only [Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
  -- The projection presents its target as `BasedCategory.ofFunctor Y.p`.
  erw [(χY.reindex f).map_id, Category.comp_id]

/-- The second projection of the modeled fiber equivalence agrees, as an indexed functor, with
the actual second projection of the fibred pseudo-pullback. -/
@[stacks 0040 "indexed second-projection compatibility for pseudo-pullback fibers"]
noncomputable def iso
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage) :
    (functor F G χP χX χY χS).comp
        (BasedCategory.PseudoPullback.reindex.explicit.snd.indexedFunctor F G χX χY χS) ≅
      CartesianBasedFunctor.Indexed.explicit.functor
        (cartesianSnd.ofCleavage F G χX χY) χP χY :=
  Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mkIso
    (fun U ↦ Fiber.comparison.sndIso
      F.toBasedFunctor G.toBasedFunctor U)
    (fun f P ↦ naturality
      F G χP χX χY χS f P)

/-- Components of the indexed second-projection comparison are the canonical second-projection
identifications of the fiber equivalences. -/
@[simp]
theorem iso.app
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χP : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.Cleavage)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) (χS : S.p.Cleavage)
    (U : C) :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.isoApp
        (iso F G χP χX χY χS) U =
      Fiber.comparison.sndIso
        F.toBasedFunctor G.toBasedFunctor U := by
  apply Iso.ext
  rfl

end snd

end BasedCategory.PseudoPullback.Fiber.reindex.indexed

end CategoryTheory
