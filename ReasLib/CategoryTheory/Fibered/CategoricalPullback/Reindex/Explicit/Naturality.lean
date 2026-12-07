module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Explicit.Construction

/-!
# Naturality of the explicit categorical-pullback reindexing comparison

This module assembles the objectwise cartesian comparison into a natural
isomorphism and records the two conjugation formulas needed to transport
reindexed fiber morphisms.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor

namespace Limits.CategoricalPullback.Reindex.explicit

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

set_option backward.isDefEq.respectTransparency false in
/-- The objectwise reindexing comparison is natural in the pullback-fiber object. -/
theorem comparisonIso.naturality.hom
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    ((χ.ofRight u).reindex a ⋙
        Fiber.forward.functor u p χ V).map φ ≫
      (comparisonIso u p χ a Y).hom =
    (comparisonIso u p χ a X).hom ≫
      (Fiber.forward.functor u p χ U ⋙
        χ.reindex (u.map a)).map φ := by
  let η := (χ.ofRight u).reindexMap a φ
  let l := ((χ.ofRight u).reindex a ⋙ Fiber.forward.functor u p χ V).map φ ≫
    (comparisonIso u p χ a Y).hom
  let r := (comparisonIso u p χ a X).hom ≫
    (Fiber.forward.functor u p χ U ⋙ χ.reindex (u.map a)).map φ
  letI := l.2
  letI := r.2
  apply Fiber.hom_ext
  apply IsStronglyCartesian.ext p (comparisonBaseMap u p a Y)
    (comparisonTargetCartesian u p χ a Y) (𝟙 (u.obj V))
  change ((Fiber.forward.map u p χ η).1 ≫ (comparisonIso u p χ a Y).hom.1) ≫
      comparisonTargetCartesian u p χ a Y =
    ((comparisonIso u p χ a X).hom.1 ≫
      (χ.reindexMap (u.map a) (Fiber.forward.map u p χ φ)).1) ≫
      comparisonTargetCartesian u p χ a Y
  have hη : η.1.snd ≫ ((χ.ofRight u).cartesianHom a Y).snd =
      ((χ.ofRight u).cartesianHom a X).snd ≫ φ.1.snd :=
    congrArg CategoricalPullback.Hom.snd (Cleavage.reindexMap.fac (χ.ofRight u) a φ)
  calc
    ((Fiber.forward.map u p χ η).1 ≫ (comparisonIso u p χ a Y).hom.1) ≫
        comparisonTargetCartesian u p χ a Y =
      (Fiber.forward.map u p χ η).1 ≫ comparisonSourceCartesian u p χ a Y := by
        rw [Category.assoc, comparisonIso.hom.fac]
    _ = comparisonSourceCartesian u p χ a X ≫ φ.1.snd := by
      dsimp [comparisonSourceCartesian]
      rw [← Category.assoc, Fiber.forward.map.fac, Category.assoc, hη,
        ← Category.assoc]
    _ = ((comparisonIso u p χ a X).hom.1 ≫
          (χ.reindexMap (u.map a) (Fiber.forward.map u p χ φ)).1) ≫
          comparisonTargetCartesian u p χ a Y := by
      symm
      calc
        _ = (comparisonIso u p χ a X).hom.1 ≫
            χ.cartesianHom (u.map a) (Fiber.forward.strict u p χ X) ≫
            (Fiber.forward.map u p χ φ).1 ≫ Fiber.forward.cartesian u p χ Y := by
          simpa only [comparisonTargetCartesian, comparisonIso.hom, Category.assoc] using
            congrArg (fun k ↦ (comparisonIso u p χ a X).hom.1 ≫ k ≫
              Fiber.forward.cartesian u p χ Y)
              (Cleavage.reindexMap.fac χ (u.map a) (Fiber.forward.map u p χ φ))
        _ = (comparisonIso u p χ a X).hom.1 ≫
            χ.cartesianHom (u.map a) (Fiber.forward.strict u p χ X) ≫
            Fiber.forward.cartesian u p χ X ≫ φ.1.snd := by
          rw [Fiber.forward.map.fac]
        _ = comparisonSourceCartesian u p χ a X ≫ φ.1.snd := by
          simpa only [comparisonTargetCartesian, comparisonIso.hom, Category.assoc] using
            congrArg (fun k ↦ k ≫ φ.1.snd) (comparisonIso.hom.fac u p χ a X)

/-- Inverse naturality of the objectwise reindexing comparison. -/
theorem comparisonIso.naturality.inv
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    (Fiber.forward.functor u p χ U ⋙
        χ.reindex (u.map a)).map φ ≫
      (comparisonIso u p χ a Y).inv =
    (comparisonIso u p χ a X).inv ≫
      ((χ.ofRight u).reindex a ⋙
        Fiber.forward.functor u p χ V).map φ := by
  exact (NatIso.ofComponents
    (F := (χ.ofRight u).reindex a ⋙ Fiber.forward.functor u p χ V)
    (G := Fiber.forward.functor u p χ U ⋙ χ.reindex (u.map a))
    (comparisonIso u p χ a)
    (fun ψ ↦ comparisonIso.naturality.hom u p χ a ψ)).inv.naturality φ

/-- The objectwise comparisons assemble into a natural isomorphism expressing compatibility of
the pullback-fiber equivalence with reindexing. -/
noncomputable def comparisonNatIso
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U) :
    (χ.ofRight u).reindex a ⋙
        Fiber.forward.functor u p χ V ≅
      Fiber.forward.functor u p χ U ⋙ χ.reindex (u.map a) :=
  NatIso.ofComponents (comparisonIso u p χ a)
    (fun φ ↦ comparisonIso.naturality.hom u p χ a φ)

/-- The forward component of the natural reindexing comparison is the explicit componentwise
comparison. -/
@[simp]
theorem comparisonNatIso.hom.app
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (comparisonNatIso u p χ a).hom.app X =
      (comparisonIso u p χ a X).hom := rfl

/-- The inverse component of the natural reindexing comparison is the explicit componentwise
comparison inverse. -/
@[simp]
theorem comparisonNatIso.inv.app
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (comparisonNatIso u p χ a).inv.app X =
      (comparisonIso u p χ a X).inv := rfl

/-- Mapping a reindexed pullback-fiber morphism through the fiber comparison is conjugation of
the reindexed right-fiber morphism by the two comparison components. -/
theorem comparisonNatIso.map.toRight
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    (Fiber.forward.functor u p χ V).map
        ((χ.ofRight u).reindexMap a φ) =
      (comparisonIso u p χ a X).hom ≫
        (χ.reindex (u.map a)).map
          ((Fiber.forward.functor u p χ U).map φ) ≫
        (comparisonIso u p χ a Y).inv := by
  exact (NatIso.naturality_2 (comparisonNatIso u p χ a) φ).symm

/-- Total-category readout of mapping a reindexed morphism through the pullback-fiber
comparison. -/
theorem comparisonNatIso.map.toRight.toTotal
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    ((Fiber.forward.functor u p χ V).map
        ((χ.ofRight u).reindexMap a φ)).1 =
      (comparisonIso u p χ a X).hom.1 ≫
        ((χ.reindex (u.map a)).map
          ((Fiber.forward.functor u p χ U).map φ)).1 ≫
        (comparisonIso u p χ a Y).inv.1 := by
  exact congrArg Subtype.val (comparisonNatIso.map.toRight u p χ a φ)

/-- Reindexing a right-fiber comparison map is conjugation of the mapped pullback-fiber
reindexing by the inverse comparison components. -/
theorem comparisonNatIso.map.fromRight
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    (χ.reindex (u.map a)).map
        ((Fiber.forward.functor u p χ U).map φ) =
      (comparisonIso u p χ a X).inv ≫
        (Fiber.forward.functor u p χ V).map
          ((χ.ofRight u).reindexMap a φ) ≫
        (comparisonIso u p χ a Y).hom := by
  exact (NatIso.naturality_1 (comparisonNatIso u p χ a) φ).symm

/-- Total-category readout of reindexing a morphism mapped through the pullback-fiber
comparison. -/
theorem comparisonNatIso.map.fromRight.toTotal
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    ((χ.reindex (u.map a)).map
        ((Fiber.forward.functor u p χ U).map φ)).1 =
      (comparisonIso u p χ a X).inv.1 ≫
        ((Fiber.forward.functor u p χ V).map
          ((χ.ofRight u).reindexMap a φ)).1 ≫
        (comparisonIso u p χ a Y).hom.1 := by
  exact congrArg Subtype.val (comparisonNatIso.map.fromRight u p χ a φ)

end Limits.CategoricalPullback.Reindex.explicit

end CategoryTheory
