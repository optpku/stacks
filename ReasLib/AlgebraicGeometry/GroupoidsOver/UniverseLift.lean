module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Size
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Elements
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Explicit universe lift over a fixed base

The forward and inverse functors are the actual ULift up/down functors.
The heterogeneous comparison uses `BasedFunctor.QuasiInverse`, not a chosen
inverse extracted from `BasedFunctor.IsEquivalence`.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor Bicategory

universe uC vC uX vX uY vY w v u

namespace AlgebraicGeometry.GroupoidsOverOfSize
namespace UniverseLift

variable {C : Type uC} [Category.{vC} C]

/-- Resize a based category without changing its projection to the base. -/
def based (X : BasedCategory.{vX, uX} C) :
    BasedCategory.{max v vX, max w uX} C :=
  BasedCategory.ofFunctor
    (Cat.TwoULift.down.{uX, vX, w, v} X.obj ⋙ X.p)

/-- The based up functor has an explicit object and arrow map. -/
def up (X : BasedCategory.{vX, uX} C) : X ⥤ᵇ based.{uC, vC, uX, vX, w, v} X where
  toFunctor := Cat.TwoULift.up X.obj
  w := rfl

/-- The based down functor has an explicit object and arrow map. -/
def down (X : BasedCategory.{vX, uX} C) : based.{uC, vC, uX, vX, w, v} X ⥤ᵇ X where
  toFunctor := Cat.TwoULift.down X.obj
  w := rfl

/-- Explicit inverse data; neither direction is selected from a proposition. -/
def comparison (X : BasedCategory.{vX, uX} C) :
    BasedFunctor.QuasiInverse (up.{uC, vC, uX, vX, w, v} X) where
  inverse := down X
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Universe lift of a based functor by actual down/map/up. -/
def map {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    (F : X ⥤ᵇ Y) :
    based.{uC, vC, uX, vX, w, v} X ⥤ᵇ based.{uC, vC, uY, vY, w, v} Y :=
  down X ⋙ F ⋙ up Y

@[simp]
theorem map_id (X : BasedCategory.{vX, uX} C) :
    map.{uC, vC, uX, vX, uX, vX, w, v} (𝟭 X) = 𝟭 (based.{uC, vC, uX, vX, w, v} X) := rfl

/-- The comparison commutes strictly with every based functor. -/
theorem up_map {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    (F : X ⥤ᵇ Y) :
    up.{uC, vC, uX, vX, w, v} X ⋙ map F = F ⋙ up.{uC, vC, uY, vY, w, v} Y := rfl

/-- Lifting respects composition, since down followed by up is the identity. -/
theorem map_comp {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    {Z : BasedCategory.{vY, uY} C} (F : X ⥤ᵇ Y) (G : Y ⥤ᵇ Z) :
    map.{uC, vC, uX, vX, uY, vY, w, v} (F ⋙ G) = map F ⋙ map G := rfl

/-- Lift a based transformation by actual whiskering with down and up. -/
def mapNatTrans {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    {F G : X ⥤ᵇ Y} (a : F ⟶ G) :
    map.{uC, vC, uX, vX, uY, vY, w, v} F ⟶ map G :=
  BasedCategory.whiskerRight (BasedCategory.whiskerLeft (down X) a) (up Y)

/-- Both directions of the lifted isomorphism are supplied, rather than inferred
by an `IsIso` search in a locally groupoidal target. -/
def mapIso {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    {F G : X ⥤ᵇ Y} (e : F ≅ G) :
    map.{uC, vC, uX, vX, uY, vY, w, v} F ≅ map G where
  hom := mapNatTrans e.hom
  inv := mapNatTrans e.inv
  hom_inv_id := by
    change mapNatTrans (e.hom ≫ e.inv) = 𝟙 _
    rw [e.hom_inv_id]
    rfl
  inv_hom_id := by
    change mapNatTrans (e.inv ≫ e.hom) = 𝟙 _
    rw [e.inv_hom_id]
    rfl

/-- Resize explicit quasi-inverse data, preserving the supplied inverse formula. -/
def mapComparison {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    {F : X ⥤ᵇ Y} (e : BasedFunctor.QuasiInverse F) :
    BasedFunctor.QuasiInverse (map.{uC, vC, uX, vX, uY, vY, w, v} F) where
  inverse := map e.inverse
  unitIso := mapIso e.unitIso
  counitIso := mapIso e.counitIso

/-- The old model which raises only the Hom universe, with its actual projection. -/
def homBased (X : BasedCategory.{vX, uX} C) : BasedCategory.{max v vX, uX} C :=
  BasedCategory.ofFunctor ((ULiftHom.down : ULiftHom.{v} X.obj ⥤ X.obj) ⋙ X.p)

/-- From the old Hom-only lift to the new two-universe lift. -/
def fromHom (X : BasedCategory.{vX, uX} C) :
    homBased.{uC, vC, uX, vX, v} X ⥤ᵇ based.{uC, vC, uX, vX, w, v} X where
  toFunctor := (ULiftHom.down : ULiftHom.{v} X.obj ⥤ X.obj) ⋙ Cat.TwoULift.up X.obj
  w := rfl

/-- The inverse forgets the object lift and retains the old Hom lift. -/
def toHom (X : BasedCategory.{vX, uX} C) :
    based.{uC, vC, uX, vX, w, v} X ⥤ᵇ homBased.{uC, vC, uX, vX, v} X where
  toFunctor := Cat.TwoULift.down X.obj ⋙ (ULiftHom.up : X.obj ⥤ ULiftHom.{v} X.obj)
  w := rfl

/-- Explicit comparison with the old Hom-only lift. -/
def homComparison (X : BasedCategory.{vX, uX} C) :
    BasedFunctor.QuasiInverse (fromHom.{uC, vC, uX, vX, w, v} X) where
  inverse := toHom X
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Resizing preserves the groupoid-fibration property. Only a Prop witness is
transported here; the inverse used below remains the explicit `down`. -/
theorem based_inGroupoids (X : BasedCategory.{vX, uX} C)
    [Functor.IsFibered.InGroupoids X.p] :
    Functor.IsFibered.InGroupoids (based.{uC, vC, uX, vX, w, v} X).p := by
  exact down_comp_inGroupoids X.p

/-- Resize an arbitrary groupoid fibration, retaining explicit total-category data. -/
def lift (X : FiberedCategoryOver.Groupoids.{uC, vC, uX, vX} C) :
    FiberedCategoryOver.Groupoids.{uC, vC, max w uX, max v vX} C :=
  ⟨based.{uC, vC, uX, vX, w, v} X.toBasedCategory, based_inGroupoids X.toBasedCategory⟩

/-- The resized morphism uses only the explicit down/map/up formula. -/
def liftMap {X Y : FiberedCategoryOver.Groupoids.{uC, vC, uX, vX} C} (F : X ⟶ Y) :
    lift.{uC, vC, uX, vX, w, v} X ⟶ lift.{uC, vC, uX, vX, w, v} Y :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor (map F.hom)

/-- Package explicit inverse data in the canonical owner. Adjointification is
mathlib's proved formula; no inverse is extracted from an `IsEquivalence` proof. -/
noncomputable def equivalence
    {X Y : FiberedCategoryOver.Groupoids.{uC, vC, uX, vX} C}
    {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : BasedFunctor.QuasiInverse F) : X ≌ Y :=
  let f : X ⟶ Y := FiberedCategoryOver.Groupoids.ofBasedFunctor F
  let g : Y ⟶ X := FiberedCategoryOver.Groupoids.ofBasedFunctor e.inverse
  let unit : 𝟙 X ≅ f ≫ g := Bicategory.InducedBicategory.isoMk e.unitIso
  let counit : g ≫ f ≅ 𝟙 Y := Bicategory.InducedBicategory.isoMk e.counitIso
  Bicategory.Equivalence.mkOfAdjointifyCounit unit counit

@[simp]
theorem equivalence_hom
    {X Y : FiberedCategoryOver.Groupoids.{uC, vC, uX, vX} C}
    {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : BasedFunctor.QuasiInverse F) :
    (equivalence e).hom = FiberedCategoryOver.Groupoids.ofBasedFunctor F := rfl

@[simp]
theorem equivalence_inv
    {X Y : FiberedCategoryOver.Groupoids.{uC, vC, uX, vX} C}
    {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : BasedFunctor.QuasiInverse F) :
    (equivalence e).inv = FiberedCategoryOver.Groupoids.ofBasedFunctor e.inverse := rfl

end UniverseLift

universe uG wG vG

/-- The comparison from the ordinary slice to the resized slice, over the same site. -/
def sliceFromOld {S : Scheme.{uG}} (U : Over S) :
    (GroupoidsOver.slice U).toBasedCategory ⥤ᵇ (slice.{uG, wG, vG} U).toBasedCategory :=
  UniverseLift.up (GroupoidsOver.slice U).toBasedCategory

/-- The inverse comparison is the explicit universe-down functor. -/
def sliceToOld {S : Scheme.{uG}} (U : Over S) :
    (slice.{uG, wG, vG} U).toBasedCategory ⥤ᵇ (GroupoidsOver.slice U).toBasedCategory :=
  UniverseLift.down (GroupoidsOver.slice U).toBasedCategory

/-- Heterogeneous equivalence with the old slice, retaining both chosen formulas. -/
def sliceComparison {S : Scheme.{uG}} (U : Over S) :
    BasedFunctor.QuasiInverse (sliceFromOld.{uG, wG, vG} U) where
  inverse := sliceToOld U
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- At the old capacities the explicit comparison is a bicategorical equivalence. -/
noncomputable def sliceEquivSmall {S : Scheme.{uG}} (U : Over S) :
    GroupoidsOver.slice U ≌ slice.{uG, 0, 0} U :=
  UniverseLift.equivalence (sliceComparison U)

/-- The resized category-of-elements projection of an algebraic space. The
algebraic-space facade can reuse this owner without selecting a small model. -/
def toGroupoidsProjection {S : Scheme.{uG}} (F : AlgebraicSpace S) :
    Cat.twoULift.{uG + 1, uG, max (uG + 1) (max wG vG), max uG vG}
      F.functorOfPoints.Elementsᵒᵖ ⥤ Over S :=
  Cat.TwoULift.down F.functorOfPoints.Elementsᵒᵖ ⋙
    (CategoryOfElements.π F.functorOfPoints).leftOp

/-- Resizing the discrete category-of-elements projection preserves groupoid fibres. -/
instance toGroupoidsProjection.inGroupoids {S : Scheme.{uG}} (F : AlgebraicSpace S) :
    Functor.IsFibered.InGroupoids (toGroupoidsProjection.{uG, wG, vG} F) := by
  exact UniverseLift.down_comp_inGroupoids
    (CategoryOfElements.π F.functorOfPoints).leftOp

/-- The canonical groupoid fibration of an algebraic space at the chosen capacities. -/
def toGroupoids {S : Scheme.{uG}} (F : AlgebraicSpace S) :
    GroupoidsOverOfSize.{uG, wG, vG} S :=
  FiberedCategoryOver.Groupoids.ofFunctor (toGroupoidsProjection.{uG, wG, vG} F)

@[simp]
theorem toGroupoids.p {S : Scheme.{uG}} (F : AlgebraicSpace S) :
    (toGroupoids.{uG, wG, vG} F).p = toGroupoidsProjection.{uG, wG, vG} F := rfl

/-- A space morphism acts by its actual category-of-elements map, with down/up
on the source and target. -/
def toGroupoids.map {S : Scheme.{uG}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    toGroupoids.{uG, wG, vG} F ⟶ toGroupoids.{uG, wG, vG} G :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    { toFunctor := Cat.TwoULift.down F.functorOfPoints.Elementsᵒᵖ ⋙
        (CategoryOfElements.map f).op ⋙ Cat.TwoULift.up G.functorOfPoints.Elementsᵒᵖ
      w := rfl }

@[simp]
theorem toGroupoids.map_toFunctor {S : Scheme.{uG}} {F G : AlgebraicSpace S}
    (f : F ⟶ G) :
    FiberedCategoryOver.Groupoids.toFunctor (toGroupoids.map.{uG, wG, vG} f) =
      Cat.TwoULift.down F.functorOfPoints.Elementsᵒᵖ ⋙
        (CategoryOfElements.map f).op ⋙ Cat.TwoULift.up G.functorOfPoints.Elementsᵒᵖ := rfl

@[simp]
theorem toGroupoids.map_id {S : Scheme.{uG}} (F : AlgebraicSpace S) :
    toGroupoids.map.{uG, wG, vG} (𝟙 F) = 𝟙 (toGroupoids.{uG, wG, vG} F) := rfl

@[simp]
theorem toGroupoids.map_comp {S : Scheme.{uG}} {F G H : AlgebraicSpace S}
    (f : F ⟶ G) (g : G ⟶ H) :
    toGroupoids.map.{uG, wG, vG} (f ≫ g) =
      toGroupoids.map.{uG, wG, vG} f ≫ toGroupoids.map.{uG, wG, vG} g := rfl

end AlgebraicGeometry.GroupoidsOverOfSize
