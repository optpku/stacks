module

public import ReasLib.CategoryTheory.Fibered.Pullback.Comparison.Composition.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pullback.Map

/-!
# Computations for pullback composition

Underlying based functors, total functors, object and morphism formulas, projection equations,
and naturality with respect to `Pullback.mapCanonical`.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.FiberedCategoryOver.Pullback.Comp

universe u v w vS

variable {C D E : Type u}
variable [Category.{v} C] [Category.{v} D] [Category.{v} E]
variable (u₀ : C ⥤ D) (v₀ : D ⥤ E)
variable (X : FiberedCategoryOver.{u, v, w, vS} E)

/-- The based forward morphism of the fibred reassociation equivalence is the explicit forward
comparison. -/
@[simp]
theorem equivalence.hom.toBasedFunctor :
    FiberedCategoryOver.toBasedFunctor (equivalence u₀ v₀ X).hom =
      forwardBased u₀ v₀ X := rfl

/-- The based inverse morphism of the fibred reassociation equivalence is the explicit inverse
comparison. -/
@[simp]
theorem equivalence.inv.toBasedFunctor :
    FiberedCategoryOver.toBasedFunctor (equivalence u₀ v₀ X).inv =
      inverseBased u₀ v₀ X := rfl

/-- The total forward functor is categorical-pullback reassociation. -/
@[simp]
theorem equivalence.hom.toFunctor :
    FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom =
      CategoricalPullback.LeftProjection.forward u₀ v₀ X.p := rfl

/-- The total inverse functor is inverse categorical-pullback reassociation. -/
@[simp]
theorem equivalence.inv.toFunctor :
    FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).inv =
      CategoricalPullback.LeftProjection.inverse u₀ v₀ X.p := rfl

/-- The forward comparison retains the leftmost base object. -/
@[simp]
theorem equivalence.hom.obj.fst
    (x : (FiberedCategoryOver.pullback u₀
      (FiberedCategoryOver.pullback v₀ X)).total) :
    ((FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom).obj x).fst =
      x.fst := rfl

/-- The forward comparison retains the final total-category object. -/
@[simp]
theorem equivalence.hom.obj.snd
    (x : (FiberedCategoryOver.pullback u₀
      (FiberedCategoryOver.pullback v₀ X)).total) :
    ((FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom).obj x).snd =
      x.snd.snd := rfl

/-- The forward comparison composes the two structural pullback isomorphisms. -/
@[simp]
theorem equivalence.hom.obj.iso
    (x : (FiberedCategoryOver.pullback u₀
      (FiberedCategoryOver.pullback v₀ X)).total) :
    ((FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom).obj x).iso =
      v₀.mapIso x.iso ≪≫ x.snd.iso := rfl

/-- On morphisms, the forward comparison retains the leftmost component. -/
@[simp]
theorem equivalence.hom.map.fst
    {x y : (FiberedCategoryOver.pullback u₀
      (FiberedCategoryOver.pullback v₀ X)).total} (f : x ⟶ y) :
    ((FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom).map f).fst =
      f.fst := rfl

/-- On morphisms, the forward comparison retains the final component. -/
@[simp]
theorem equivalence.hom.map.snd
    {x y : (FiberedCategoryOver.pullback u₀
      (FiberedCategoryOver.pullback v₀ X)).total} (f : x ⟶ y) :
    ((FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom).map f).snd =
      f.snd.snd := rfl

/-- The forward comparison's total functor commutes strictly with projection to `C`. -/
theorem equivalence.hom.compProjection :
    FiberedCategoryOver.toFunctor (equivalence u₀ v₀ X).hom ⋙
        (FiberedCategoryOver.pullback (u₀ ⋙ v₀) X).p =
      (FiberedCategoryOver.pullback u₀
        (FiberedCategoryOver.pullback v₀ X)).p := rfl

private theorem transport_fst
    {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {P : A ⥤ T} {Q : B ⥤ T} {x y : CategoricalPullback P Q} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
  cases h
  rfl

private theorem transport_snd
    {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {P : A ⥤ T} {Q : B ⥤ T} {x y : CategoricalPullback P Q} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
  cases h
  rfl

private theorem based_ext
    {B : Type*} [Category* B] {S T : BasedCategory B}
    {F G : BasedFunctor S T} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- The forward pullback-composition comparison is natural in cartesian morphisms of fibred
categories. -/
theorem equivalence.hom.naturality
    {Y : FiberedCategoryOver.{u, v, w, vS} E} (F : X ⟶ Y) :
    (equivalence u₀ v₀ X).hom ≫ Pullback.mapCanonical (u₀ ⋙ v₀) F =
      Pullback.mapCanonical u₀ (Pullback.mapCanonical v₀ F) ≫
        (equivalence u₀ v₀ Y).hom := by
  apply ObjectProperty.FullSubcategory.ext
  apply based_ext
  change CategoricalPullback.LeftProjection.forward u₀ v₀ X.p ⋙
      Pullback.totalMap (u₀ ⋙ v₀) F =
    Pullback.totalMap u₀ (Pullback.mapCanonical v₀ F) ⋙
      CategoricalPullback.LeftProjection.forward u₀ v₀ Y.p
  apply Functor.ext
  · intro x y f
    apply CategoricalPullback.hom_ext
    · simp only [CategoricalPullback.comp_fst, transport_fst]
      change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]
    · simp only [CategoricalPullback.comp_snd, transport_snd]
      change (FiberedCategoryOver.toFunctor F).map f.snd.snd =
        𝟙 _ ≫ (FiberedCategoryOver.toFunctor F).map f.snd.snd ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]
  · intro x
    change CategoricalPullback.mk x.fst ((FiberedCategoryOver.toFunctor F).obj x.snd.snd) _ =
      CategoricalPullback.mk x.fst ((FiberedCategoryOver.toFunctor F).obj x.snd.snd) _
    congr 1
    apply Iso.ext
    change (Pullback.square (u₀ ⋙ v₀) F).iso.hom.app
        ((CategoricalPullback.LeftProjection.forward u₀ v₀ X.p).obj x) =
      v₀.map ((Pullback.square u₀ (Pullback.mapCanonical v₀ F)).iso.hom.app x) ≫
        (Pullback.square v₀ F).iso.hom.app x.snd
    dsimp only [Pullback.square, BasedFunctor.projectionIso]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.associator_inv_app, eqToIso.inv, eqToHom_app]
    change (v₀.map x.iso.hom ≫ x.snd.iso.hom) ≫ eqToHom _ ≫ 𝟙 _ =
      v₀.map (x.iso.hom ≫ eqToHom _ ≫ 𝟙 _) ≫
        (x.snd.iso.hom ≫ eqToHom _ ≫ 𝟙 _)
    change (v₀.map x.iso.hom ≫ x.snd.iso.hom) ≫
        eqToHom (congrArg (fun H : X.total ⥤ E => H.obj x.snd.snd)
          (FiberedCategoryOver.comm F).symm) ≫ 𝟙 _ =
      v₀.map (x.iso.hom ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (x.snd.iso.hom ≫ eqToHom (congrArg (fun H : X.total ⥤ E => H.obj x.snd.snd)
          (FiberedCategoryOver.comm F).symm) ≫ 𝟙 _)
    simp only [Category.comp_id, Category.assoc]

/-- The inverse pullback-composition comparison is natural in cartesian morphisms of fibred
categories. -/
theorem equivalence.inv.naturality
    {Y : FiberedCategoryOver.{u, v, w, vS} E} (F : X ⟶ Y) :
    (equivalence u₀ v₀ X).inv ≫
        Pullback.mapCanonical u₀ (Pullback.mapCanonical v₀ F) =
      Pullback.mapCanonical (u₀ ⋙ v₀) F ≫
        (equivalence u₀ v₀ Y).inv := by
  apply ObjectProperty.FullSubcategory.ext
  apply based_ext
  change CategoricalPullback.LeftProjection.inverse u₀ v₀ X.p ⋙
      Pullback.totalMap u₀ (Pullback.mapCanonical v₀ F) =
    Pullback.totalMap (u₀ ⋙ v₀) F ⋙
      CategoricalPullback.LeftProjection.inverse u₀ v₀ Y.p
  apply Functor.ext
  · intro x y f
    apply CategoricalPullback.hom_ext
    · simp only [CategoricalPullback.comp_fst, transport_fst]
      change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]
    · simp only [CategoricalPullback.comp_snd, transport_snd]
      apply CategoricalPullback.hom_ext
      · change u₀.map f.fst = 𝟙 _ ≫ u₀.map f.fst ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
      · change (FiberedCategoryOver.toFunctor F).map f.snd =
          𝟙 _ ≫ (FiberedCategoryOver.toFunctor F).map f.snd ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
  · intro x
    change CategoricalPullback.mk x.fst _ _ = CategoricalPullback.mk x.fst _ _
    congr 1
    apply Iso.ext
    change (𝟙 (u₀.obj x.fst) ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
    simp

end CategoryTheory.FiberedCategoryOver.Pullback.Comp
