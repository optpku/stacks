module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Fiberwise
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Equivalence
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Explicit.Naturality
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Computations.Composition

/-!
# Explicit indexed fiber comparison for a categorical pullback

For a specified cleavage on the right leg, the first projection of a
categorical pullback induces a fiberwise equivalence compatible with every
reindexing functor. This is the choice-explicit owner of that indexed
comparison. The selected-cleavage and canonical-pseudofunctor specializations
are layered in sibling modules.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Limits.CategoricalPullback.Indexed.explicit

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Identity coherence for the indexed fiber comparison associated with an explicit cleavage. -/
theorem functor.naturality.id.hom
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    (U : C) (X : (π₁ u p).Fiber U) :
    (Fiber.forward.functor u p χ U).map
          (((χ.ofRight u).toPseudofunctor.mapIdOp U).inv.toNatTrans.app X) ≫
        (Reindex.explicit.comparisonNatIso u p χ (𝟙 U)).hom.app X =
      (χ.toPseudofunctor.mapIdOp'
        (u.obj U) (u.map (𝟙 U)) (u.map_id U)).inv.toNatTrans.app
          ((Fiber.forward.functor u p χ U).obj X) := by
  let η : X ⟶ (χ.ofRight u).reindexObj (𝟙 U) X :=
    ((χ.ofRight u).toPseudofunctor.mapIdOp U).inv.toNatTrans.app X
  let ρ : Fiber.forward.strict u p χ X ⟶
      χ.reindexObj (u.map (𝟙 U)) (Fiber.forward.strict u p χ X) :=
    (χ.toPseudofunctor.mapIdOp'
    (u.obj U) (u.map (𝟙 U)) (u.map_id U)).inv.toNatTrans.app
      ((Fiber.forward.functor u p χ U).obj X)
  have hη : η.1 ≫ (χ.ofRight u).cartesianHom (𝟙 U) X = 𝟙 X.1 := by
    change (Cleavage.Reindex.idIsoApp (χ.ofRight u) U X).hom.1 ≫ _ = _
    exact Cleavage.Reindex.idIsoApp.hom.fac (χ.ofRight u) U X
  have hunit (a : u.obj U ⟶ u.obj U) (ha : a = 𝟙 (u.obj U)) :
      ((χ.toPseudofunctor.mapIdOp' (u.obj U) a ha).inv.toNatTrans.app
        (Fiber.forward.strict u p χ X)).1 ≫
          χ.cartesianHom a (Fiber.forward.strict u p χ X) =
        𝟙 (Fiber.forward.strict u p χ X).1 := by
    subst a
    change ((χ.toPseudofunctor.mapId'
      (𝟙 (LocallyDiscrete.mk (op (u.obj U)))) rfl).inv.toNatTrans.app
        (Fiber.forward.strict u p χ X)).1 ≫ _ = _
    rw [χ.toPseudofunctor.mapId'_eq_mapId]
    change (Cleavage.Reindex.idIsoApp χ (u.obj U)
      (Fiber.forward.strict u p χ X)).hom.1 ≫ _ = _
    exact Cleavage.Reindex.idIsoApp.hom.fac χ (u.obj U) _
  let l := (Fiber.forward.functor u p χ U).map η ≫
    (Reindex.explicit.comparisonNatIso u p χ (𝟙 U)).hom.app X
  letI := l.2
  letI := ρ.2
  apply Fiber.hom_ext
  apply IsStronglyCartesian.ext p (Reindex.explicit.comparisonBaseMap u p (𝟙 U) X)
    (Reindex.explicit.comparisonTargetCartesian u p χ (𝟙 U) X) (𝟙 (u.obj U))
  change ((Fiber.forward.map u p χ η).1 ≫
      (Reindex.explicit.comparisonIso u p χ (𝟙 U) X).hom.1) ≫ _ = ρ.1 ≫ _
  rw [Category.assoc, Reindex.explicit.comparisonIso.hom.fac]
  change (Fiber.forward.map u p χ η).1 ≫
      (Fiber.forward.cartesian u p χ ((χ.ofRight u).reindexObj (𝟙 U) X) ≫
        ((χ.ofRight u).cartesianHom (𝟙 U) X).snd) =
    ρ.1 ≫ (χ.cartesianHom (u.map (𝟙 U)) (Fiber.forward.strict u p χ X) ≫
      Fiber.forward.cartesian u p χ X)
  erw [← Category.assoc, Fiber.forward.map.fac, Category.assoc]
  have hηsnd := congrArg CategoricalPullback.Hom.snd hη
  change η.1.snd ≫ ((χ.ofRight u).cartesianHom (𝟙 U) X).snd = 𝟙 X.1.snd at hηsnd
  erw [hηsnd, Category.comp_id, ← Category.assoc, hunit, Category.id_comp]

/-- Inverse identity coherence for the indexed fiber comparison associated with an explicit
cleavage. -/
theorem functor.naturality.id.inv
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    (U : C) (X : (π₁ u p).Fiber U) :
    (Reindex.explicit.comparisonNatIso u p χ (𝟙 U)).inv.app X ≫
        (Fiber.forward.functor u p χ U).map
          (((χ.ofRight u).toPseudofunctor.mapIdOp U).hom.toNatTrans.app X) =
      (χ.toPseudofunctor.mapIdOp'
        (u.obj U) (u.map (𝟙 U)) (u.map_id U)).hom.toNatTrans.app
          ((Fiber.forward.functor u p χ U).obj X) := by
  exact (Iso.inv_eq_inv
    (((Fiber.forward.functor u p χ U).mapIso
      ((Cat.Hom.toNatIso ((χ.ofRight u).toPseudofunctor.mapIdOp U)).app X)).symm ≪≫
      (Reindex.explicit.comparisonNatIso u p χ (𝟙 U)).app X)
    ((Cat.Hom.toNatIso (χ.toPseudofunctor.mapIdOp'
      (u.obj U) (u.map (𝟙 U)) (u.map_id U))).app
        ((Fiber.forward.functor u p χ U).obj X)).symm).2
    (functor.naturality.id.hom u p χ U X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition coherence for the indexed fiber comparison associated with an explicit
cleavage. -/
theorem functor.naturality.comp.hom
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (Reindex.explicit.comparisonNatIso u p χ (g ≫ f)).hom.app X ≫
        (χ.toPseudofunctor.mapCompOp'
          (u.map f) (u.map g) (u.map (g ≫ f))
          (u.map_comp g f).symm).hom.toNatTrans.app
            ((Fiber.forward.functor u p χ U).obj X) =
      (Fiber.forward.functor u p χ W).map
          (((χ.ofRight u).toPseudofunctor.mapCompOp f g).hom.toNatTrans.app X) ≫
        (Reindex.explicit.comparisonNatIso u p χ g).hom.app
          (((χ.ofRight u).toPseudofunctor.map
            f.op.toLoc).toFunctor.obj X) ≫
        (χ.toPseudofunctor.map (u.map g).op.toLoc).toFunctor.map
          ((Reindex.explicit.comparisonNatIso u p χ f).hom.app X) := by
  let μ : (χ.ofRight u).reindexObj (g ≫ f) X ⟶
      (χ.ofRight u).reindexObj g ((χ.ofRight u).reindexObj f X) :=
    ((χ.ofRight u).toPseudofunctor.mapCompOp f g).hom.toNatTrans.app X
  let α := (Reindex.explicit.comparisonIso u p χ f X).hom
  let β := (Reindex.explicit.comparisonIso u p χ g
    ((χ.ofRight u).reindexObj f X)).hom
  let δ : χ.reindexObj (u.map (g ≫ f)) (Fiber.forward.strict u p χ X) ⟶
      χ.reindexObj (u.map g) (χ.reindexObj (u.map f) (Fiber.forward.strict u p χ X)) :=
    (χ.toPseudofunctor.mapCompOp'
    (u.map f) (u.map g) (u.map (g ≫ f)) (u.map_comp g f).symm).hom.toNatTrans.app
      (Fiber.forward.strict u p χ X)
  let T := χ.cartesianHom (u.map g) (χ.reindexObj (u.map f) (Fiber.forward.strict u p χ X)) ≫
    χ.cartesianHom (u.map f) (Fiber.forward.strict u p χ X) ≫
      Fiber.forward.cartesian u p χ X
  letI : p.IsStronglyCartesian (u.map f)
      (χ.cartesianHom (u.map f) (Fiber.forward.strict u p χ X)) :=
    (χ.reindexLift _ _).isStronglyCartesian
  letI : p.IsStronglyCartesian (u.map g)
      (χ.cartesianHom (u.map g) (χ.reindexObj (u.map f) (Fiber.forward.strict u p χ X))) :=
    (χ.reindexLift _ _).isStronglyCartesian
  letI : p.IsStronglyCartesian
      (u.map g ≫ u.map f ≫ (Fiber.forward.iso u p X).hom) T := by
    dsimp [T]
    infer_instance
  let l := (Reindex.explicit.comparisonIso u p χ (g ≫ f) X).hom ≫ δ
  let r := Fiber.forward.map u p χ μ ≫ β ≫ χ.reindexMap (u.map g) α
  letI := l.2
  letI := r.2
  apply Fiber.hom_ext
  apply IsStronglyCartesian.ext p
    (u.map g ≫ u.map f ≫ (Fiber.forward.iso u p X).hom) T (𝟙 (u.obj W))
  change ((Reindex.explicit.comparisonIso u p χ (g ≫ f) X).hom.1 ≫ δ.1) ≫ T =
    ((Fiber.forward.map u p χ μ).1 ≫ β.1 ≫ (χ.reindexMap (u.map g) α).1) ≫ T
  have hδ : δ.1 ≫ T = Reindex.explicit.comparisonTargetCartesian u p χ (g ≫ f) X := by
    dsimp only [δ, T, Reindex.explicit.comparisonTargetCartesian]
    erw [Cleavage.toPseudofunctor.mapCompOp'.hom.app.fac_assoc]
  have hμ : μ.1 ≫ (χ.ofRight u).cartesianHom g ((χ.ofRight u).reindexObj f X) ≫
      (χ.ofRight u).cartesianHom f X = (χ.ofRight u).cartesianHom (g ≫ f) X := by
    exact Cleavage.Reindex.compIsoApp.hom.fac (χ.ofRight u) f g X
  have hμsnd := congrArg CategoricalPullback.Hom.snd hμ
  change μ.1.snd ≫ ((χ.ofRight u).cartesianHom g ((χ.ofRight u).reindexObj f X)).snd ≫
    ((χ.ofRight u).cartesianHom f X).snd =
      ((χ.ofRight u).cartesianHom (g ≫ f) X).snd at hμsnd
  rw [Category.assoc, hδ, Reindex.explicit.comparisonIso.hom.fac]
  symm
  change ((Fiber.forward.map u p χ μ).1 ≫ β.1 ≫ (χ.reindexMap (u.map g) α).1) ≫
      (χ.cartesianHom (u.map g) (χ.reindexObj (u.map f) (Fiber.forward.strict u p χ X)) ≫
        χ.cartesianHom (u.map f) (Fiber.forward.strict u p χ X) ≫
          Fiber.forward.cartesian u p χ X) = _
  simp only [Category.assoc]
  erw [Cleavage.reindexMap.fac_assoc]
  change (Fiber.forward.map u p χ μ).1 ≫ β.1 ≫
      χ.cartesianHom (u.map g) (Fiber.forward.strict u p χ ((χ.ofRight u).reindexObj f X)) ≫
        (α.1 ≫ Reindex.explicit.comparisonTargetCartesian u p χ f X) = _
  rw [Reindex.explicit.comparisonIso.hom.fac]
  have hβ : β.1 ≫
      χ.cartesianHom (u.map g) (Fiber.forward.strict u p χ ((χ.ofRight u).reindexObj f X)) ≫
        Fiber.forward.cartesian u p χ ((χ.ofRight u).reindexObj f X) ≫
          ((χ.ofRight u).cartesianHom f X).snd =
      Fiber.forward.cartesian u p χ
        ((χ.ofRight u).reindexObj g ((χ.ofRight u).reindexObj f X)) ≫
          ((χ.ofRight u).cartesianHom g ((χ.ofRight u).reindexObj f X)).snd ≫
            ((χ.ofRight u).cartesianHom f X).snd := by
    simpa only [β, Reindex.explicit.comparisonTargetCartesian,
      Reindex.explicit.comparisonSourceCartesian, Category.assoc] using
        (Reindex.explicit.comparisonIso.hom.fac_assoc u p χ g
          ((χ.ofRight u).reindexObj f X) (((χ.ofRight u).cartesianHom f X).snd))
  change (Fiber.forward.map u p χ μ).1 ≫ β.1 ≫
      χ.cartesianHom (u.map g) (Fiber.forward.strict u p χ ((χ.ofRight u).reindexObj f X)) ≫
        (Fiber.forward.cartesian u p χ ((χ.ofRight u).reindexObj f X) ≫
          ((χ.ofRight u).cartesianHom f X).snd) = _
  erw [hβ, Fiber.forward.map.fac_assoc, hμsnd] <;> rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse composition coherence for the indexed fiber comparison associated with an explicit
cleavage. -/
theorem functor.naturality.comp.inv
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (χ.toPseudofunctor.map (u.map g).op.toLoc).toFunctor.map
          ((Reindex.explicit.comparisonNatIso u p χ f).inv.app X) ≫
        (Reindex.explicit.comparisonNatIso u p χ g).inv.app
          (((χ.ofRight u).toPseudofunctor.map
            f.op.toLoc).toFunctor.obj X) ≫
        (Fiber.forward.functor u p χ W).map
          (((χ.ofRight u).toPseudofunctor.mapCompOp f g).inv.toNatTrans.app X) =
      (χ.toPseudofunctor.mapCompOp'
          (u.map f) (u.map g) (u.map (g ≫ f))
          (u.map_comp g f).symm).inv.toNatTrans.app
            ((Fiber.forward.functor u p χ U).obj X) ≫
        (Reindex.explicit.comparisonNatIso u p χ (g ≫ f)).inv.app X := by
  let A := (Reindex.explicit.comparisonNatIso u p χ (g ≫ f)).app X
  let B := (Cat.Hom.toNatIso (χ.toPseudofunctor.mapCompOp'
    (u.map f) (u.map g) (u.map (g ≫ f)) (u.map_comp g f).symm)).app
      ((Fiber.forward.functor u p χ U).obj X)
  let M := (Fiber.forward.functor u p χ W).mapIso
    ((Cat.Hom.toNatIso ((χ.ofRight u).toPseudofunctor.mapCompOp f g)).app X)
  let N := (Reindex.explicit.comparisonNatIso u p χ g).app
    (((χ.ofRight u).toPseudofunctor.map f.op.toLoc).toFunctor.obj X)
  let P := (χ.toPseudofunctor.map (u.map g).op.toLoc).toFunctor.mapIso
    ((Reindex.explicit.comparisonNatIso u p χ f).app X)
  have h : (A ≪≫ B).hom = (M ≪≫ N ≪≫ P).hom := by
    simpa only [A, B, M, N, P, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso, Category.assoc] using
      (functor.naturality.comp.hom u p χ f g X)
  simpa only [A, B, M, N, P, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Cat.Hom.toNatIso, Category.assoc] using
    ((Iso.inv_eq_inv (A ≪≫ B) (M ≪≫ N ≪≫ P)).2 h).symm

/-- The fiber comparison for a categorical pullback, together with its coherent compatibility
with all reindexing functors. -/
noncomputable def functor
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor u
      (χ.ofRight u).toPseudofunctor χ.toPseudofunctor where
  app U := Fiber.forward.functor u p χ U
  naturality f := Reindex.explicit.comparisonNatIso u p χ f
  naturality_id U X := functor.naturality.id.hom u p χ U X
  naturality_comp f g X := functor.naturality.comp.hom u p χ f g X

/-- The component of the explicit indexed comparison is the explicit fiber functor. -/
@[simp]
theorem functor.app
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) (U : C) :
    (functor u p χ).app U = Fiber.forward.functor u p χ U := by
  rfl

/-- The naturality isomorphism of the explicit indexed comparison is the explicit reindexing
comparison. -/
@[simp]
theorem functor.naturality
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (f : V ⟶ U) :
    (functor u p χ).naturality f =
      Reindex.explicit.comparisonNatIso u p χ f := by
  rfl

/-- Forward naturality component of the explicit indexed comparison. -/
@[simp]
theorem functor.naturality.hom.app
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    ((functor u p χ).naturality f).hom.app X =
      (Reindex.explicit.comparisonIso u p χ f X).hom := by
  rfl

/-- Inverse naturality component of the explicit indexed comparison. -/
@[simp]
theorem functor.naturality.inv.app
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    ((functor u p χ).naturality f).inv.app X =
      (Reindex.explicit.comparisonIso u p χ f X).inv := by
  rfl

/-- Restricted-morphism transport through the explicit indexed comparison. -/
@[simp]
theorem functor.mapHom
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {X : (π₁ u p).Fiber U₁} {Y : (π₁ u p).Fiber U₂}
    (φ :
      (((χ.ofRight u).toPseudofunctor.map
        f₁.op.toLoc).toFunctor.obj X) ⟶
      (((χ.ofRight u).toPseudofunctor.map
        f₂.op.toLoc).toFunctor.obj Y)) :
    (functor u p χ).mapHom f₁ f₂ φ =
      (Reindex.explicit.comparisonNatIso u p χ f₁).inv.app X ≫
        (Fiber.forward.functor u p χ V).map φ ≫
        (Reindex.explicit.comparisonNatIso u p χ f₂).hom.app Y := by
  rfl

/-- Total-category readout of restricted-morphism transport through the explicit indexed
comparison. -/
theorem functor.mapHom.toTotal
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {X : (π₁ u p).Fiber U₁} {Y : (π₁ u p).Fiber U₂}
    (φ :
      (((χ.ofRight u).toPseudofunctor.map
        f₁.op.toLoc).toFunctor.obj X) ⟶
      (((χ.ofRight u).toPseudofunctor.map
        f₂.op.toLoc).toFunctor.obj Y)) :
    ((functor u p χ).mapHom f₁ f₂ φ).1 =
      ((Reindex.explicit.comparisonNatIso u p χ f₁).inv.app X).1 ≫
        ((Fiber.forward.functor u p χ V).map φ).1 ≫
        ((Reindex.explicit.comparisonNatIso u p χ f₂).hom.app Y).1 := by
  rfl

/-- The explicit indexed comparison is an equivalence on every fiber. -/
instance functor.fiberwiseEquivalence
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) :
    (functor u p χ).FiberwiseEquivalence := by
  refine ⟨fun U ↦ ?_⟩
  change (Fiber.forward.functor u p χ U).IsEquivalence
  infer_instance

end Limits.CategoricalPullback.Indexed.explicit

end CategoryTheory
