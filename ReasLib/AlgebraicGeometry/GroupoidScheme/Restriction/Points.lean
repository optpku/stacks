module

public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction

/-!
# Points of a restricted groupoid scheme

This module identifies the groupoid of points of a restricted groupoid scheme with the induced
category obtained by restricting the original point groupoid along the object map.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The endpoints of an original pointwise arrow over the image of `U'` give the second
projection needed to lift that arrow to the restricted arrow scheme. -/
theorem liftPointArrow_condition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) :
    p.arrow ≫ G.toPreRelation.hom = prod.lift y x ≫ prod.map g g := by
  change p.arrow ≫ prod.lift G.t G.s = prod.lift y x ≫ prod.map g g
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc]
    exact p.target
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]
    exact p.source

/-- Lift an original pointwise arrow whose endpoints lie in `U'` to the restricted arrow
scheme. -/
def liftPointArrow {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) :
    T ⟶ (G.toPreRelation.pullback g).left :=
  Limits.pullback.lift p.arrow (prod.lift y x) (liftPointArrow_condition G g p)

/-- Lift an arrow of the induced category to the restricted point groupoid. -/
def liftPoint {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) : (pullback G g).PointHom x y where
  arrow := liftPointArrow G g p
  source := by
    change Limits.pullback.lift p.arrow (prod.lift y x) _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) = x
    rw [Limits.pullback.lift_snd_assoc]
    exact prod.lift_snd _ _
  target := by
    change Limits.pullback.lift p.arrow (prod.lift y x) _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) = y
    rw [Limits.pullback.lift_snd_assoc]
    exact prod.lift_fst _ _

/-- Mapping a lifted pointwise arrow recovers its original underlying arrow. -/
theorem map_liftPoint_arrow {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) :
    (((pullbackHom G g).mapPoints.app (Opposite.op T)).map (liftPoint G g p)).arrow =
      p.arrow := by
  rw [Hom.mapPoints_app_map_arrow]
  change liftPointArrow G g p ≫ pullbackArrow G g = p.arrow
  exact Limits.pullback.lift_fst _ _ _

/-- Mapping a lifted pointwise arrow recovers the original pointwise morphism. -/
theorem map_liftPoint {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) :
    ((pullbackHom G g).mapPoints.app (Opposite.op T)).map (liftPoint G g p) = p := by
  apply PointHom.ext
  exact map_liftPoint_arrow G g p

/-- The canonical map on restricted points is injective on each set of morphisms. -/
theorem pullbackPointHom_ext {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y : T ⟶ U'}
    {p q : (pullback G g).PointHom x y}
    (h : ((pullbackHom G g).mapPoints.app (Opposite.op T)).map p =
      ((pullbackHom G g).mapPoints.app (Opposite.op T)).map q) : p = q := by
  apply PointHom.ext
  apply pullbackArrow_hom_ext G g
  · exact congrArg PointHom.arrow h
  · exact p.source.trans q.source.symm
  · exact p.target.trans q.target.symm

/-- Lifting an identity gives the identity at the restricted object. -/
theorem liftPoint_id {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} (x : T ⟶ U') :
    liftPoint G g (@CategoryStruct.id (G.groupoidPoints T) _ (x ≫ g)) =
      @CategoryStruct.id ((pullback G g).groupoidPoints T) _ x := by
  apply PointHom.ext
  change Limits.pullback.lift ((x ≫ g) ≫ G.e) (prod.lift x x) _ =
    x ≫ Limits.pullback.lift (g ≫ G.e) (diag U') _
  apply Limits.pullback.hom_ext
  · simp only [Limits.pullback.lift_fst, Category.assoc]
  · simp only [Limits.pullback.lift_snd, Category.assoc]
    apply prod.hom_ext <;> simp [diag, Category.assoc]

/-- Lifting pointwise arrows preserves their composition. -/
theorem liftPoint_comp {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) {T : Over S} {x y z : T ⟶ U'}
    (p : G.PointHom (x ≫ g) (y ≫ g)) (q : G.PointHom (y ≫ g) (z ≫ g)) :
    liftPoint G g
        (@CategoryStruct.comp (G.groupoidPoints T) _ (x ≫ g) (y ≫ g) (z ≫ g) p q) =
      @CategoryStruct.comp ((pullback G g).groupoidPoints T) _ x y z
        (liftPoint G g p) (liftPoint G g q) := by
  apply pullbackPointHom_ext G g (T := T) (x := x) (y := z)
  exact (map_liftPoint G g _).trans
    ((((pullbackHom G g).mapPoints.app (Opposite.op T)).map_comp
      (liftPoint G g p) (liftPoint G g q)).trans
        (congrArg₂
          (@CategoryStruct.comp (G.groupoidPoints T) _ (x ≫ g) (y ≫ g) (z ≫ g))
          (map_liftPoint G g p) (map_liftPoint G g q))).symm

/-- The object map on `T`-points induced by the morphism `g : U' ⟶ G.U`. -/
def restrictionObjectMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    (T ⟶ U') → G.groupoidPoints T :=
  fun x ↦ x ≫ g

/-- The restriction object map is postcomposition with `g`. -/
theorem restrictionObjectMap_apply {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) (x : T ⟶ U') :
    restrictionObjectMap G g T x = x ≫ g := rfl

/-- The functor from restricted points to the category induced from the original point
groupoid. -/
def pointsToInducedFunctor {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    (pullback G g).groupoidPoints T ⥤
      InducedCategory (G.groupoidPoints T) (fun x : T ⟶ U' ↦ x ≫ g) where
  obj x := x
  map p := InducedCategory.homMk
    (((pullbackHom G g).mapPoints.app (Opposite.op T)).map p)
  map_id := by
    intro x
    apply InducedCategory.hom_ext
    exact ((pullbackHom G g).mapPoints.app (Opposite.op T)).map_id _
  map_comp := by
    intro X Y Z f h
    apply InducedCategory.hom_ext
    exact ((pullbackHom G g).mapPoints.app (Opposite.op T)).map_comp f h

/-- The functor from the induced category back to the restricted point groupoid. -/
def pointsFromInducedFunctor {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    InducedCategory (G.groupoidPoints T) (fun x : T ⟶ U' ↦ x ≫ g) ⥤
      (pullback G g).groupoidPoints T where
  obj x := x
  map p := liftPoint G g p.hom
  map_id := by
    intro x
    exact liftPoint_id G g x
  map_comp := by
    intro x y z p q
    exact liftPoint_comp G g (x := x) (y := y) (z := z) p.hom q.hom

/-- Naturality of the identity components for the unit of the pointwise restriction
equivalence. -/
theorem pointsPullbackUnit_naturality {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S)
    {x y : (pullback G g).groupoidPoints T} (p : x ⟶ y) :
    (𝟭 ((pullback G g).groupoidPoints T)).map p ≫ (Iso.refl y).hom =
      (Iso.refl x).hom ≫
        (pointsToInducedFunctor G g T ⋙ pointsFromInducedFunctor G g T).map p := by
  calc
    _ = p := CategoryTheory.Category.comp_id p
    _ = (pointsToInducedFunctor G g T ⋙ pointsFromInducedFunctor G g T).map p := by
      apply pullbackPointHom_ext G g
      exact (map_liftPoint G g _).symm
    _ = _ := (CategoryTheory.Category.id_comp _).symm

/-- The unit isomorphism for the pointwise restriction equivalence. -/
def pointsPullbackUnitIso {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    𝟭 ((pullback G g).groupoidPoints T) ≅
      pointsToInducedFunctor G g T ⋙ pointsFromInducedFunctor G g T :=
  NatIso.ofComponents (fun x ↦ Iso.refl x) (pointsPullbackUnit_naturality G g T)

/-- Naturality of the identity components for the counit of the pointwise restriction
equivalence. -/
theorem pointsPullbackCounit_naturality {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S)
    {x y : InducedCategory (G.groupoidPoints T) (fun z : T ⟶ U' ↦ z ≫ g)}
    (p : x ⟶ y) :
    (pointsFromInducedFunctor G g T ⋙ pointsToInducedFunctor G g T).map p ≫
        (Iso.refl y).hom =
      (Iso.refl x).hom ≫
        (𝟭 (InducedCategory (G.groupoidPoints T)
          (fun z : T ⟶ U' ↦ z ≫ g))).map p := by
  calc
    _ = (pointsFromInducedFunctor G g T ⋙ pointsToInducedFunctor G g T).map p :=
      CategoryTheory.Category.comp_id _
    _ = p := by
      apply InducedCategory.hom_ext
      exact map_liftPoint G g p.hom
    _ = _ := (CategoryTheory.Category.id_comp p).symm

/-- The counit isomorphism for the pointwise restriction equivalence. -/
def pointsPullbackCounitIso {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    pointsFromInducedFunctor G g T ⋙ pointsToInducedFunctor G g T ≅
      𝟭 (InducedCategory (G.groupoidPoints T) (fun x : T ⟶ U' ↦ x ≫ g)) :=
  NatIso.ofComponents (fun x ↦ Iso.refl x) (pointsPullbackCounit_naturality G g T)

/-- The identity unit and counit satisfy the triangle identity. -/
theorem pointsPullbackTriangle {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S)
    (x : (pullback G g).groupoidPoints T) :
    (pointsToInducedFunctor G g T).map ((pointsPullbackUnitIso G g T).hom.app x) ≫
        (pointsPullbackCounitIso G g T).hom.app ((pointsToInducedFunctor G g T).obj x) =
      𝟙 ((pointsToInducedFunctor G g T).obj x) := by
  change (pointsToInducedFunctor G g T).map (𝟙 x) ≫
    𝟙 ((pointsToInducedFunctor G g T).obj x) = _
  exact (CategoryTheory.Category.comp_id _).trans ((pointsToInducedFunctor G g T).map_id x)

/-- The groupoid of `T`-points of a restriction is canonically equivalent to the category
induced from the original point groupoid along `x ↦ x ≫ g`. -/
def pointsPullbackEquivalence {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    (pullback G g).groupoidPoints T ≌
      InducedCategory (G.groupoidPoints T) (fun x : T ⟶ U' ↦ x ≫ g) where
  functor := pointsToInducedFunctor G g T
  inverse := pointsFromInducedFunctor G g T
  unitIso := pointsPullbackUnitIso G g T
  counitIso := pointsPullbackCounitIso G g T
  functor_unitIso_comp := pointsPullbackTriangle G g T

/-- The pointwise restriction equivalence followed by the induced functor is the functor on
points defined by the canonical groupoid morphism. -/
theorem pointsPullbackEquivalence_comp {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (T : Over S) :
    (pointsPullbackEquivalence G g T).functor ⋙
        CategoryTheory.inducedFunctor (restrictionObjectMap G g T) =
      (pullbackHom G g).mapPoints.app (Opposite.op T) := by
  apply CategoryTheory.Functor.hext
  · intro x
    rfl
  · intro x y p
    apply PointHom.hext (by rfl) (by rfl)
    rfl

end AlgebraicGeometry.GroupoidScheme

