module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Chosen
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Reindex.Explicit.Naturality
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic

/-!
# Chosen reindexing comparison for categorical-pullback fibers

This is the `Functor.IsFibered` specialization of the explicit reindexing
comparison. The explicit module remains the canonical owner of the concrete
cartesian construction and choice-free coherence data.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor

namespace Limits.CategoricalPullback.Reindex.chosen

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The selected objectwise identity comparison for pullback-fiber reindexing. -/
noncomputable def idIsoApp
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    (U : C) (X : (π₁ u p).Fiber U) :
    X ≅ (Cleavage.chosen.reindex u p (𝟙 U)).obj X :=
  Cleavage.Reindex.idIsoApp (Cleavage.chosen u p) U X

/-- The selected objectwise composition comparison for pullback-fiber reindexing. -/
noncomputable def compIsoApp
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (Cleavage.chosen.reindex u p (b ≫ a)).obj X ≅
      (Cleavage.chosen.reindex u p b).obj
        ((Cleavage.chosen.reindex u p a).obj X) :=
  Cleavage.Reindex.compIsoApp (Cleavage.chosen u p) a b X

/-- The selected identity comparisons for the induced pullback cleavage assemble naturally. -/
noncomputable def idIso
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered] (U : C) :
    𝟭 ((π₁ u p).Fiber U) ≅ Cleavage.chosen.reindex u p (𝟙 U) :=
  Cleavage.Reindex.idIso (Cleavage.chosen u p) U

/-- The selected composition comparisons for the induced pullback cleavage assemble naturally. -/
noncomputable def compIso
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V) :
    Cleavage.chosen.reindex u p (b ≫ a) ≅
      Cleavage.chosen.reindex u p a ⋙
        Cleavage.chosen.reindex u p b :=
  Cleavage.Reindex.compIso (Cleavage.chosen u p) a b

/-- The forward component of the selected identity comparison is the selected objectwise
identity comparison. -/
@[simp]
theorem idIso.hom.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    (U : C) (X : (π₁ u p).Fiber U) :
    (idIso u p U).hom.app X = (idIsoApp u p U X).hom := rfl

/-- The inverse component of the selected identity comparison is the inverse selected
objectwise identity comparison. -/
@[simp]
theorem idIso.inv.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    (U : C) (X : (π₁ u p).Fiber U) :
    (idIso u p U).inv.app X = (idIsoApp u p U X).inv := rfl

/-- The forward component of the selected composition comparison is the selected objectwise
composition comparison. -/
@[simp]
theorem compIso.hom.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (compIso u p a b).hom.app X = (compIsoApp u p a b X).hom := rfl

/-- The inverse component of the selected composition comparison is the inverse selected
objectwise composition comparison. -/
@[simp]
theorem compIso.inv.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (compIso u p a b).inv.app X = (compIsoApp u p a b X).inv := rfl

/-- Selected compatibility of pullback-fiber comparison with reindexing. Both source and target
reindexing choices are induced from the same selected cleavage on `p`. -/
noncomputable def comparisonNatIso
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U) :
    Cleavage.chosen.reindex u p a ⋙
        Fiber.chosen.functor u p V ≅
      Fiber.chosen.functor u p U ⋙ Chosen.reindex p (u.map a) :=
  Reindex.explicit.comparisonNatIso u p (Cleavage.ofIsFibered p) a

/-- Forward component of the selected reindexing comparison. -/
@[simp]
theorem comparisonNatIso.hom.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (comparisonNatIso u p a).hom.app X =
      (Reindex.explicit.comparisonIso
        u p (Cleavage.ofIsFibered p) a X).hom := rfl

/-- Inverse component of the selected reindexing comparison. -/
@[simp]
theorem comparisonNatIso.inv.app
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (comparisonNatIso u p a).inv.app X =
      (Reindex.explicit.comparisonIso
        u p (Cleavage.ofIsFibered p) a X).inv := rfl

/-- Mapping selected pullback-fiber reindexing through the comparison into the right fiber. -/
theorem comparisonNatIso.map.toRight
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    (Fiber.chosen.functor u p V).map
        (Cleavage.chosen.reindexMap u p a φ) =
      (comparisonNatIso u p a).hom.app X ≫
        (Chosen.reindex p (u.map a)).map
          ((Fiber.chosen.functor u p U).map φ) ≫
        (comparisonNatIso u p a).inv.app Y := by
  exact (NatIso.naturality_2 (comparisonNatIso u p a) φ).symm

/-- Total-category readout of `comparisonNatIso.map.toRight`. -/
theorem comparisonNatIso.map.toRight.toTotal
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    ((Fiber.chosen.functor u p V).map
        (Cleavage.chosen.reindexMap u p a φ)).1 =
      ((comparisonNatIso u p a).hom.app X).1 ≫
        ((Chosen.reindex p (u.map a)).map
          ((Fiber.chosen.functor u p U).map φ)).1 ≫
        ((comparisonNatIso u p a).inv.app Y).1 := by
  exact congrArg Subtype.val (comparisonNatIso.map.toRight u p a φ)

/-- Reindexing a right-fiber comparison map back through the selected pullback fiber. -/
theorem comparisonNatIso.map.fromRight
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    (Chosen.reindex p (u.map a)).map
        ((Fiber.chosen.functor u p U).map φ) =
      (comparisonNatIso u p a).inv.app X ≫
        (Fiber.chosen.functor u p V).map
          (Cleavage.chosen.reindexMap u p a φ) ≫
        (comparisonNatIso u p a).hom.app Y := by
  exact (NatIso.naturality_1 (comparisonNatIso u p a) φ).symm

/-- Total-category readout of `comparisonNatIso.map.fromRight`. -/
theorem comparisonNatIso.map.fromRight.toTotal
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (a : V ⟶ U)
    {X Y : (π₁ u p).Fiber U} (φ : X ⟶ Y) :
    ((Chosen.reindex p (u.map a)).map
        ((Fiber.chosen.functor u p U).map φ)).1 =
      ((comparisonNatIso u p a).inv.app X).1 ≫
        ((Fiber.chosen.functor u p V).map
          (Cleavage.chosen.reindexMap u p a φ)).1 ≫
        ((comparisonNatIso u p a).hom.app Y).1 := by
  exact congrArg Subtype.val (comparisonNatIso.map.fromRight u p a φ)

set_option backward.isDefEq.respectTransparency false in
/-- The forward identity coherence boundary for the selected comparison. -/
theorem comparisonNatIso.id.hom
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    (U : C) (X : (π₁ u p).Fiber U) :
    (Fiber.chosen.functor u p U).map (idIsoApp u p U X).hom ≫
        (comparisonNatIso u p (𝟙 U)).hom.app X ≫
        (Chosen.Reindex.congrIsoApp p (u.map_id U)
          ((Fiber.chosen.functor u p U).obj X)).hom =
      (Chosen.Reindex.idIsoApp p (u.obj U)
        ((Fiber.chosen.functor u p U).obj X)).hom := by
  let χ := Cleavage.ofIsFibered p
  let ρ := χ.ofRight u
  let F := Fiber.forward.functor u p χ U
  let β := Cleavage.Reindex.idIsoApp ρ U X
  let Z := F.obj X
  letI : p.IsStronglyCartesian (Fiber.forward.iso u p X).hom
      (Fiber.forward.cartesian u p χ X) :=
    (χ.reindexLift (Fiber.forward.iso u p X).hom (Fiber.forward.obj u p X)).isStronglyCartesian
  letI : IsIso (Fiber.forward.cartesian u p χ X) :=
    IsStronglyCartesian.isIso_of_base_isIso p (Fiber.forward.iso u p X).hom
      (Fiber.forward.cartesian u p χ X)
  change F.map β.hom ≫ (explicit.comparisonIso u p χ (𝟙 U) X).hom ≫
      (Cleavage.Reindex.congrIsoApp χ (u.map_id U) Z).hom =
    (Cleavage.Reindex.idIsoApp χ (u.obj U) Z).hom
  apply Cleavage.cartesianHom.ext χ (𝟙 (u.obj U))
  apply (cancel_mono (Fiber.forward.cartesian u p χ X)).1
  simp only [Category.assoc]
  change ((F.map β.hom).1 ≫ (explicit.comparisonIso u p χ (𝟙 U) X).hom.1 ≫
      (Cleavage.Reindex.congrIsoApp χ (u.map_id U) Z).hom.1) ≫
        χ.cartesianHom (𝟙 (u.obj U)) Z ≫ Fiber.forward.cartesian u p χ X =
    (Cleavage.Reindex.idIsoApp χ (u.obj U) Z).hom.1 ≫
      χ.cartesianHom (𝟙 (u.obj U)) Z ≫ Fiber.forward.cartesian u p χ X
  have hβ : β.hom.1.snd ≫ (ρ.cartesianHom (𝟙 U) X).snd = 𝟙 X.1.snd :=
    congrArg CategoricalPullback.Hom.snd (Cleavage.Reindex.idIsoApp.hom.fac ρ U X)
  calc
    _ = (F.map β.hom).1 ≫ (explicit.comparisonIso u p χ (𝟙 U) X).hom.1 ≫
        explicit.comparisonTargetCartesian u p χ (𝟙 U) X := by
      dsimp [explicit.comparisonTargetCartesian]
      simp only [Z, F, Fiber.forward.functor, Category.assoc,
        Cleavage.Reindex.congrIsoApp.hom.fac_assoc]
    _ = (F.map β.hom).1 ≫ explicit.comparisonSourceCartesian u p χ (𝟙 U) X := by
      rw [explicit.comparisonIso.hom.fac]
    _ = Fiber.forward.cartesian u p χ X := by
      change (Fiber.forward.map u p χ β.hom).1 ≫
        (Fiber.forward.cartesian u p χ (ρ.reindexObj (𝟙 U) X) ≫
          (ρ.cartesianHom (𝟙 U) X).snd) = _
      rw [← Category.assoc, Fiber.forward.map.fac, Category.assoc, hβ, Category.comp_id]
    _ = _ := by
      simpa only [Category.id_comp] using
        (Cleavage.Reindex.idIsoApp.hom.fac_assoc χ (u.obj U) Z
          (Fiber.forward.cartesian u p χ X)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse identity coherence boundary for the selected comparison. -/
theorem comparisonNatIso.id.inv
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    (U : C) (X : (π₁ u p).Fiber U) :
    (Chosen.Reindex.idIsoApp p (u.obj U)
          ((Fiber.chosen.functor u p U).obj X)).inv =
      (Chosen.Reindex.congrIsoApp p (u.map_id U)
          ((Fiber.chosen.functor u p U).obj X)).inv ≫
        (comparisonNatIso u p (𝟙 U)).inv.app X ≫
        (Fiber.chosen.functor u p U).map (idIsoApp u p U X).inv := by
  have h :
      (Fiber.chosen.functor u p U).mapIso (idIsoApp u p U X) ≪≫
          (comparisonNatIso u p (𝟙 U)).app X ≪≫
          Chosen.Reindex.congrIsoApp p (u.map_id U)
            ((Fiber.chosen.functor u p U).obj X) =
        Chosen.Reindex.idIsoApp p (u.obj U)
          ((Fiber.chosen.functor u p U).obj X) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc] using
      comparisonNatIso.id.hom u p U X
  simpa only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] using
    (congrArg Iso.inv h).symm

set_option backward.isDefEq.respectTransparency false in
/-- The forward composition coherence boundary for the selected comparison. -/
theorem comparisonNatIso.comp.hom
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (comparisonNatIso u p (b ≫ a)).hom.app X ≫
        (Chosen.Reindex.specifiedCompIsoApp p (u.map a) (u.map b)
          (u.map (b ≫ a)) (u.map_comp b a).symm
          ((Fiber.chosen.functor u p U).obj X)).hom =
      (Fiber.chosen.functor u p W).map (compIsoApp u p a b X).hom ≫
        (comparisonNatIso u p b).hom.app
          ((Cleavage.chosen.reindex u p a).obj X) ≫
        (Chosen.reindex p (u.map b)).map
          ((comparisonNatIso u p a).hom.app X) := by
  let χ := Cleavage.ofIsFibered p
  let ρ := χ.ofRight u
  let A := ρ.reindexObj a X
  let B := ρ.reindexObj b A
  let T := ρ.reindexObj (b ≫ a) X
  let Z := Fiber.forward.strict u p χ X
  let F := Fiber.forward.functor u p χ W
  let β := Cleavage.Reindex.compIsoApp ρ a b X
  let α := explicit.comparisonIso u p χ a X
  let γ := explicit.comparisonIso u p χ b A
  let δ := Cleavage.Reindex.specifiedCompIsoApp χ (u.map a) (u.map b)
    (u.map (b ≫ a)) (u.map_comp b a).symm Z
  let κ := explicit.comparisonIso u p χ (b ≫ a) X
  let target := χ.cartesianHom (u.map b) (χ.reindexObj (u.map a) Z) ≫
    χ.cartesianHom (u.map a) Z ≫ Fiber.forward.cartesian u p χ X
  letI : p.IsStronglyCartesian (Fiber.forward.iso u p X).hom
      (Fiber.forward.cartesian u p χ X) :=
    (χ.reindexLift (Fiber.forward.iso u p X).hom (Fiber.forward.obj u p X)).isStronglyCartesian
  letI : p.IsStronglyCartesian (u.map a) (χ.cartesianHom (u.map a) Z) :=
    (χ.reindexLift (u.map a) Z).isStronglyCartesian
  letI : p.IsStronglyCartesian (u.map b)
      (χ.cartesianHom (u.map b) (χ.reindexObj (u.map a) Z)) :=
    (χ.reindexLift (u.map b) (χ.reindexObj (u.map a) Z)).isStronglyCartesian
  letI : p.IsStronglyCartesian
      (u.map b ≫ u.map a ≫ (Fiber.forward.iso u p X).hom) target := by
    change p.IsStronglyCartesian
      (u.map b ≫ u.map a ≫ (Fiber.forward.iso u p X).hom)
      (χ.cartesianHom (u.map b) (χ.reindexObj (u.map a) Z) ≫
        χ.cartesianHom (u.map a) Z ≫ Fiber.forward.cartesian u p χ X)
    infer_instance
  change κ.hom ≫ δ.hom = F.map β.hom ≫ γ.hom ≫ (χ.reindex (u.map b)).map α.hom
  let l := κ.hom ≫ δ.hom
  let r := F.map β.hom ≫ γ.hom ≫ (χ.reindex (u.map b)).map α.hom
  letI := l.2
  letI := r.2
  apply Fiber.hom_ext
  apply IsStronglyCartesian.ext p
    (u.map b ≫ u.map a ≫ (Fiber.forward.iso u p X).hom) target (𝟙 (u.obj W))
  change (κ.hom.1 ≫ δ.hom.1) ≫ target =
    ((F.map β.hom).1 ≫ γ.hom.1 ≫ (χ.reindexMap (u.map b) α.hom).1) ≫ target
  have ha : α.hom.1 ≫ χ.cartesianHom (u.map a) Z ≫
      Fiber.forward.cartesian u p χ X =
    Fiber.forward.cartesian u p χ A ≫ (ρ.cartesianHom a X).snd :=
    explicit.comparisonIso.hom.fac u p χ a X
  have hb : γ.hom.1 ≫ χ.cartesianHom (u.map b) (Fiber.forward.strict u p χ A) ≫
      Fiber.forward.cartesian u p χ A =
    Fiber.forward.cartesian u p χ B ≫ (ρ.cartesianHom b A).snd :=
    explicit.comparisonIso.hom.fac u p χ b A
  have hβ : β.hom.1.snd ≫ (ρ.cartesianHom b A).snd ≫
      (ρ.cartesianHom a X).snd = (ρ.cartesianHom (b ≫ a) X).snd :=
    congrArg CategoricalPullback.Hom.snd (Cleavage.Reindex.compIsoApp.hom.fac ρ a b X)
  calc
    _ = κ.hom.1 ≫ explicit.comparisonTargetCartesian u p χ (b ≫ a) X := by
      simpa only [target, explicit.comparisonTargetCartesian,
        explicit.comparisonIso.hom, δ, Z, Cleavage.reindex.obj, Category.assoc] using
        congrArg (fun k ↦ κ.hom.1 ≫ k ≫ Fiber.forward.cartesian u p χ X)
          (Cleavage.Reindex.specifiedCompIsoApp.hom.fac χ (u.map a) (u.map b)
            (u.map (b ≫ a)) (u.map_comp b a).symm Z)
    _ = explicit.comparisonSourceCartesian u p χ (b ≫ a) X :=
      explicit.comparisonIso.hom.fac u p χ (b ≫ a) X
    _ = _ := by
      symm
      calc
        _ = (F.map β.hom).1 ≫ γ.hom.1 ≫
            χ.cartesianHom (u.map b) (Fiber.forward.strict u p χ A) ≫
            α.hom.1 ≫ χ.cartesianHom (u.map a) Z ≫
            Fiber.forward.cartesian u p χ X := by
          simpa only [target, explicit.comparisonIso.hom,
            explicit.comparisonSource, explicit.comparisonTarget, A, Z, ρ, Category.assoc] using
            congrArg (fun k ↦ (F.map β.hom).1 ≫ γ.hom.1 ≫ k ≫
              χ.cartesianHom (u.map a) Z ≫ Fiber.forward.cartesian u p χ X)
              (Cleavage.reindexMap.fac χ (u.map b) α.hom)
        _ = (F.map β.hom).1 ≫ γ.hom.1 ≫
            χ.cartesianHom (u.map b) (Fiber.forward.strict u p χ A) ≫
            Fiber.forward.cartesian u p χ A ≫ (ρ.cartesianHom a X).snd := by
          rw [ha]
        _ = (F.map β.hom).1 ≫ Fiber.forward.cartesian u p χ B ≫
            (ρ.cartesianHom b A).snd ≫ (ρ.cartesianHom a X).snd := by
          simpa only [Category.assoc] using
            congrArg (fun k ↦ (F.map β.hom).1 ≫ k ≫ (ρ.cartesianHom a X).snd) hb
        _ = Fiber.forward.cartesian u p χ T ≫ β.hom.1.snd ≫
            (ρ.cartesianHom b A).snd ≫ (ρ.cartesianHom a X).snd := by
          simpa only [F, Fiber.forward.functor, A, B, T, Category.assoc] using
            congrArg (fun k ↦ k ≫ (ρ.cartesianHom b A).snd ≫ (ρ.cartesianHom a X).snd)
              (Fiber.forward.map.fac u p χ β.hom)
        _ = explicit.comparisonSourceCartesian u p χ (b ≫ a) X := by
          rw [hβ]
          rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition coherence boundary for the selected comparison. -/
theorem comparisonNatIso.comp.inv
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V W : C} (a : V ⟶ U) (b : W ⟶ V)
    (X : (π₁ u p).Fiber U) :
    (Chosen.Reindex.specifiedCompIsoApp p (u.map a) (u.map b)
          (u.map (b ≫ a)) (u.map_comp b a).symm
          ((Fiber.chosen.functor u p U).obj X)).inv ≫
        (comparisonNatIso u p (b ≫ a)).inv.app X =
      (Chosen.reindex p (u.map b)).map
          ((comparisonNatIso u p a).inv.app X) ≫
        (comparisonNatIso u p b).inv.app
          ((Cleavage.chosen.reindex u p a).obj X) ≫
        (Fiber.chosen.functor u p W).map (compIsoApp u p a b X).inv := by
  have h :
      (comparisonNatIso u p (b ≫ a)).app X ≪≫
          Chosen.Reindex.specifiedCompIsoApp p (u.map a) (u.map b)
            (u.map (b ≫ a)) (u.map_comp b a).symm
            ((Fiber.chosen.functor u p U).obj X) =
        (Fiber.chosen.functor u p W).mapIso (compIsoApp u p a b X) ≪≫
          (comparisonNatIso u p b).app ((Cleavage.chosen.reindex u p a).obj X) ≪≫
          (Chosen.reindex p (u.map b)).mapIso ((comparisonNatIso u p a).app X) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc] using
      comparisonNatIso.comp.hom u p a b X
  simpa only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] using
    congrArg Iso.inv h

end Limits.CategoricalPullback.Reindex.chosen

end CategoryTheory
