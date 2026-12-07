module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.LocallyGroupoidal
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Full faithfulness of canonical slice fibrations

Terminal-object evaluation identifies morphisms between canonical slice fibrations up to
`2`-isomorphism with morphisms between their representing objects.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids.slice

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

/-- Passing the identity slice morphism to the homotopy category gives the identity class. -/
theorem functor.mapId (X : C) :
    Bicategory.HomotopyCategory.mkHom (overMap (𝟙 X)) =
      𝟙 (Bicategory.HomotopyCategory.mk (slice X)) := by
  change Bicategory.HomotopyCategory.mkHom
    (ofBasedFunctor (X := slice X) (Y := slice X) (BasedCategory.overMap (𝟙 X))) = _
  rw [BasedCategory.overMap.id]
  rfl

/-- Passing composition of canonical slice morphisms to the homotopy category gives composition
of their classes. -/
theorem functor.mapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Bicategory.HomotopyCategory.mkHom (overMap (f ≫ g)) =
      Bicategory.HomotopyCategory.mkHom (overMap f) ≫
        Bicategory.HomotopyCategory.mkHom (overMap g) := by
  change Bicategory.HomotopyCategory.mkHom
    (ofBasedFunctor (X := slice X) (Y := slice Z) (BasedCategory.overMap (f ≫ g))) = _
  rw [BasedCategory.overMap.comp]
  rfl

variable (C) in
/-- The canonical functor sending an object to its slice fibration in the homotopy category. -/
@[stacks 04SF "canonical slice functor to the homotopy category"]
def functor :
    C ⥤ Bicategory.HomotopyCategory (FiberedCategoryOver.Groupoids C) where
  obj X := Bicategory.HomotopyCategory.mk (slice X)
  map f := Bicategory.HomotopyCategory.mkHom (overMap f)
  map_id X := functor.mapId X
  map_comp f g := functor.mapComp f g

/-- Recover `X ⟶ Y` from `C/X ⟶ C/Y` by evaluating at `𝟙 X`. -/
@[stacks 04SF "recover a morphism from a map of slice fibrations"]
def eval {X Y : C} (F : slice X ⟶ slice Y) : X ⟶ Y :=
  (FiberedCategoryOver.Groupoids.commIso F).inv.app (Over.mk (𝟙 X)) ≫
    ((FiberedCategoryOver.Groupoids.toFunctor F).obj (Over.mk (𝟙 X))).hom

namespace eval

/-- Evaluation of the canonical slice morphism recovers the base morphism. -/
theorem overMap {X Y : C} (f : X ⟶ Y) :
    eval (FiberedCategoryOver.Groupoids.overMap f) = f := by
  change eqToHom (rfl : X = X) ≫ (𝟙 X ≫ f) = f
  simp

/-- `2`-isomorphic slice morphisms recover the same base morphism. -/
theorem eq_of_isomorphic {X Y : C} {F G : slice X ⟶ slice Y}
    (h : IsIsomorphic F G) : eval F = eval G := by
  obtain ⟨i⟩ := h
  let a : Over X := Over.mk (𝟙 X)
  let FF : Over X ⥤ Over Y := toFunctor F
  let GG : Over X ⥤ Over Y := toFunctor G
  let eF : FF ⋙ Over.forget Y ≅ Over.forget X := commIso F
  let eG : GG ⋙ Over.forget Y ≅ Over.forget X := commIso G
  let eta : FF ⟶ GG := toNatTrans i.hom
  haveI : Functor.IsHomLift (Over.forget Y) (𝟙 X) (eta.app a) :=
    (toBasedNatTrans i.hom).isHomLift' a
  have hleft : eF.inv.app a ≫ (eta.app a).left = eG.inv.app a := by
    let hF : (FF.obj a).left = X := (toBasedFunctor F).w_obj a
    let hG : (GG.obj a).left = X := (toBasedFunctor G).w_obj a
    have hFi : eF.inv.app a = eqToHom hF.symm := eqToHom_app (comm F).symm a
    have hGi : eG.inv.app a = eqToHom hG.symm := eqToHom_app (comm G).symm a
    have hp : (eta.app a).left = eqToHom hF ≫ 𝟙 X ≫ eqToHom hG.symm :=
      IsHomLift.fac' (Over.forget Y) (𝟙 X) (eta.app a)
    calc
      _ = eqToHom hF.symm ≫ (eta.app a).left := congrArg (· ≫ (eta.app a).left) hFi
      _ = eqToHom hG.symm := by rw [hp]; simp
      _ = _ := hGi.symm
  change eF.inv.app a ≫ (FF.obj a).hom = eG.inv.app a ≫ (GG.obj a).hom
  calc
    _ = eF.inv.app a ≫ ((eta.app a).left ≫ (GG.obj a).hom) :=
      congrArg (eF.inv.app a ≫ ·) (Over.w (eta.app a)).symm
    _ = (eF.inv.app a ≫ (eta.app a).left) ≫ (GG.obj a).hom :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ (GG.obj a).hom) hleft

/-- Evaluation at `𝟙 X` is surjective on morphisms between slice fibrations. -/
theorem surjective (X Y : C) :
    Function.Surjective (eval : (slice X ⟶ slice Y) → (X ⟶ Y)) := by
  intro f
  exact ⟨FiberedCategoryOver.Groupoids.overMap f, eval.overMap f⟩

/-- The slice arrow of the image of an object is determined by terminal evaluation. -/
theorem obj_hom {X Y : C} (F : slice X ⟶ slice Y) (a : Over X) :
    (commIso F).hom.app a ≫ (a.hom ≫ eval F) = ((toFunctor F).obj a).hom := by
  let FF : Over X ⥤ Over Y := toFunctor F
  let e : FF ⋙ Over.forget Y ≅ Over.forget X := commIso F
  let t : a ⟶ Over.mk (𝟙 X) := Over.homMk a.hom (Category.comp_id a.hom)
  have hn := e.hom.naturality t
  change (FF.map t).left ≫ e.hom.app (Over.mk (𝟙 X)) = e.hom.app a ≫ a.hom at hn
  change e.hom.app a ≫ (a.hom ≫ (e.inv.app (Over.mk (𝟙 X)) ≫
    (FF.obj (Over.mk (𝟙 X))).hom)) = (FF.obj a).hom
  calc
    _ = (e.hom.app a ≫ a.hom) ≫ e.inv.app (Over.mk (𝟙 X)) ≫
        (FF.obj (Over.mk (𝟙 X))).hom := (Category.assoc _ _ _).symm
    _ = ((FF.map t).left ≫ e.hom.app (Over.mk (𝟙 X))) ≫
        e.inv.app (Over.mk (𝟙 X)) ≫ (FF.obj (Over.mk (𝟙 X))).hom :=
      congrArg (· ≫ e.inv.app (Over.mk (𝟙 X)) ≫ (FF.obj (Over.mk (𝟙 X))).hom) hn.symm
    _ = (FF.map t).left ≫ (FF.obj (Over.mk (𝟙 X))).hom :=
      (Category.assoc _ _ _).trans (congrArg ((FF.map t).left ≫ ·)
        ((e.app (Over.mk (𝟙 X))).hom_inv_id_assoc _))
    _ = _ := Over.w (FF.map t)

/-- A slice morphism is isomorphic over the base to postcomposition by its evaluation. -/
theorem isomorphic_overMap {X Y : C} (F : slice X ⟶ slice Y) :
    IsIsomorphic F (FiberedCategoryOver.Groupoids.overMap (eval F)) := by
  let FF : Over X ⥤ Over Y := toFunctor F
  let c : FF ⋙ Over.forget Y ≅ Over.forget X := commIso F
  let ea (a : Over X) : FF.obj a ≅ (Over.map (eval F)).obj a :=
    Over.isoMk (c.app a) (obj_hom F a)
  let e : FF ≅ Over.map (eval F) := NatIso.ofComponents ea
    (by
      intro a b f
      apply Over.OverMorphism.ext
      exact c.hom.naturality f)
  have he (a : Over X) :
      Functor.IsHomLift (Over.forget Y) (𝟙 a.left) (e.hom.app a) := by
    change Functor.IsHomLift (Over.forget Y) (𝟙 a.left) (ea a).hom
    let h : (FF.obj a).left = a.left := (toBasedFunctor F).w_obj a
    have hc : c.hom.app a = eqToHom h := eqToHom_app (comm F) a
    apply IsHomLift.of_fac (Over.forget Y) _ _ h rfl
    change 𝟙 a.left = eqToHom h.symm ≫ c.hom.app a ≫ 𝟙 a.left
    rw [hc]
    simp
  exact ⟨Bicategory.InducedBicategory.isoMk (BasedNatIso.mkNatIso e he)⟩

/-- Two slice morphisms have the same evaluation exactly when they are `2`-isomorphic. -/
theorem eq_iff_isomorphic {X Y : C} (F G : slice X ⟶ slice Y) :
    eval F = eval G ↔ IsIsomorphic F G := by
  constructor
  · intro h
    obtain ⟨i⟩ := isomorphic_overMap F
    obtain ⟨j⟩ := isomorphic_overMap G
    exact ⟨i ≪≫ eqToIso (congrArg FiberedCategoryOver.Groupoids.overMap h) ≪≫ j.symm⟩
  · exact eq_of_isomorphic

/-- Evaluation as a functor to the discrete category of base morphisms. -/
@[stacks 04SF "discrete evaluation of morphisms between slice fibrations"]
noncomputable def functor (X Y : C) :
    (slice X ⟶ slice Y) ⥤ Discrete (X ⟶ Y) where
  obj F := Discrete.mk (eval F)
  map eta := Discrete.eqToHom (eval.eq_of_isomorphic ⟨asIso eta⟩)

namespace functor

/-- Discrete evaluation sends a slice morphism to its terminal-object evaluation. -/
@[simp]
theorem obj (X Y : C) (F : slice X ⟶ slice Y) :
    (eval.functor X Y).obj F = Discrete.mk (eval F) := rfl

/-- The map of discrete evaluation is the equality morphism induced by invariance under the
given `2`-cell. -/
@[simp]
theorem map (X Y : C) {F G : slice X ⟶ slice Y} (eta : F ⟶ G) :
    (eval.functor X Y).map eta =
      Discrete.eqToHom (eval.eq_of_isomorphic ⟨asIso eta⟩) := rfl

end functor

/-- Evaluation descended to homotopy classes of slice morphisms. -/
@[stacks 04SF "evaluation on homotopy classes of slice morphisms"]
noncomputable def desc (X Y : C) :
    (Bicategory.HomotopyCategory.mk (slice X) ⟶
      Bicategory.HomotopyCategory.mk (slice Y)) → (X ⟶ Y) :=
  ConnectedComponents.liftFunctor _ (functor X Y)

namespace desc

/-- Descended evaluation computes on a represented class by evaluating its representative. -/
@[simp]
theorem mkHom {X Y : C} (F : slice X ⟶ slice Y) :
    desc X Y (Bicategory.HomotopyCategory.mkHom F) = eval F := rfl

/-- Mapping a homotopy class after evaluation recovers the original class. -/
theorem map_preimage {X Y : C}
    (f : Bicategory.HomotopyCategory.mk (slice X) ⟶
      Bicategory.HomotopyCategory.mk (slice Y)) :
    (slice.functor C).map (desc X Y f) = f := by
  refine Quotient.inductionOn f ?_
  intro F
  change Bicategory.HomotopyCategory.mkHom
    (FiberedCategoryOver.Groupoids.overMap (eval F)) =
    Bicategory.HomotopyCategory.mkHom F
  obtain ⟨i⟩ := eval.isomorphic_overMap F
  exact Quotient.sound (Zigzag.of_hom i.inv)

/-- Evaluating the canonical image of a base morphism recovers that morphism. -/
theorem preimage_map {X Y : C} (f : X ⟶ Y) :
    desc X Y ((slice.functor C).map f) = f := by
  exact eval.overMap f

end desc

end eval

namespace functor

/-- The canonical slice functor sends `X` to the class of its slice fibration. -/
@[simp]
theorem obj (X : C) :
    (slice.functor C).obj X = Bicategory.HomotopyCategory.mk (slice X) := rfl

/-- The canonical slice functor sends `f` to the class of `overMap f`. -/
@[simp]
theorem map {X Y : C} (f : X ⟶ Y) :
    (slice.functor C).map f = Bicategory.HomotopyCategory.mkHom (overMap f) := rfl

variable (C) in
/-- The canonical slice functor is fully faithful; its preimage is terminal-object evaluation. -/
@[stacks 04SF "full faithfulness of the canonical slice functor"]
noncomputable def fullyFaithful : (slice.functor C).FullyFaithful where
  preimage {X Y} := slice.eval.desc X Y
  map_preimage := slice.eval.desc.map_preimage
  preimage_map := slice.eval.desc.preimage_map

/-- The canonical slice functor is full. -/
@[stacks 04SF "fullness of the canonical slice functor"]
instance full : (slice.functor C).Full := (fullyFaithful C).full

/-- The canonical slice functor is faithful. -/
@[stacks 04SF "faithfulness of the canonical slice functor"]
instance faithful : (slice.functor C).Faithful := (fullyFaithful C).faithful

namespace fullyFaithful

/-- The preimage supplied by full faithfulness evaluates represented homotopy classes. -/
@[simp]
theorem preimage_mkHom {X Y : C} (F : slice X ⟶ slice Y) :
    (fullyFaithful C).preimage (Bicategory.HomotopyCategory.mkHom F) = slice.eval F := rfl

end fullyFaithful

end functor

/-- Homotopy classes of slice morphisms are canonically equivalent to base morphisms. -/
@[stacks 04SF "homotopy classes of slice morphisms"]
noncomputable def evalEquiv (X Y : C) :
    (Bicategory.HomotopyCategory.mk (slice X) ⟶
      Bicategory.HomotopyCategory.mk (slice Y)) ≃ (X ⟶ Y) :=
  (functor.fullyFaithful C).homEquiv.symm

namespace evalEquiv

/-- The forward map of the Hom equivalence is descended terminal-object evaluation. -/
@[simp]
theorem apply {X Y : C}
    (f : Bicategory.HomotopyCategory.mk (slice X) ⟶
      Bicategory.HomotopyCategory.mk (slice Y)) :
    evalEquiv X Y f = eval.desc X Y f := rfl

/-- The forward map evaluates a represented homotopy class. -/
@[simp]
theorem apply.mkHom {X Y : C} (F : slice X ⟶ slice Y) :
    evalEquiv X Y (Bicategory.HomotopyCategory.mkHom F) = slice.eval F := rfl

/-- The inverse map is represented by canonical slice postcomposition. -/
@[simp]
theorem symm.apply {X Y : C} (f : X ⟶ Y) :
    (evalEquiv X Y).symm f =
      Bicategory.HomotopyCategory.mkHom (FiberedCategoryOver.Groupoids.overMap f) := rfl

end evalEquiv

end CategoryTheory.FiberedCategoryOver.Groupoids.slice

/- Data and axiom audit: the inverse Hom map is the explicit descended terminal-object
evaluation. `sorryAx` is confined to functor, inverse, and bicategorical coherence laws. -/
