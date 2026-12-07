module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Yoneda representatives of total objects

Objects of a category fibred in groupoids over schemes determine slice
morphisms, and slice morphisms can be evaluated at the identity object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open FiberedCategoryOver.Groupoids.YonedaSlice
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}}

/-- The 2-Yoneda 1-morphism `x : U ⟶ X` associated to an object `x` of `X`
lying over a scheme `U`. -/
def yonedaHom (X : GroupoidsOver S) (x : X.total) :
    slice (X.p.obj x) ⟶ X :=
  representative ⟨x, rfl⟩

/-- `yonedaHom X x` is the groupoid-fibred Yoneda representative of the fiber
object `⟨x, rfl⟩`. -/
theorem yonedaHom_spec (X : GroupoidsOver S) (x : X.total) :
    yonedaHom X x = representative ⟨x, rfl⟩ := rfl

open FiberedCategoryOver.Groupoids

set_option backward.isDefEq.respectTransparency false in
/-- Compare the selected pullbacks at `t` by their cartesian arrows to `x`.
Both directions are cartesian factorizations. -/
def yonedaHomCompComponent (X : GroupoidsOver S) {x y : X.total} (a : y ⟶ x)
    (t : Over (X.p.obj y)) :
    (toFunctor (yonedaHom X y)).obj t ≅
      (toFunctor (overMap (X.p.map a) ≫ yonedaHom X x)).obj t := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  letI : X.p.IsStronglyCartesian t.hom (χ.cartesianHom t.hom ⟨y, rfl⟩) :=
    (χ.reindexLift t.hom ⟨y, rfl⟩).isStronglyCartesian
  letI : X.p.IsStronglyCartesian (X.p.map a) a :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian X.p (X.p.map a) a
  letI : X.p.IsStronglyCartesian (t.hom ≫ X.p.map a)
      (χ.cartesianHom t.hom ⟨y, rfl⟩ ≫ a) := inferInstance
  letI : X.p.IsStronglyCartesian (t.hom ≫ X.p.map a)
      (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩) :=
    (χ.reindexLift (t.hom ≫ X.p.map a) ⟨x, rfl⟩).isStronglyCartesian
  exact Functor.IsStronglyCartesian.domainIsoOfBaseIso X.p
    (f := t.hom ≫ X.p.map a) (f' := t.hom ≫ X.p.map a)
    (g := Iso.refl t.left) (Category.id_comp _).symm
    (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩)
    (χ.cartesianHom t.hom ⟨y, rfl⟩ ≫ a)

/-- The forward comparison is the factor of the arrow to `x` through its
selected cartesian lift. -/
theorem yonedaHomCompComponent_hom_fac (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) (t : Over (X.p.obj y)) :
    (yonedaHomCompComponent X a t).hom ≫
        (Functor.Cleavage.ofIsFibered X.p).cartesianHom
          (t.hom ≫ X.p.map a) ⟨x, rfl⟩ =
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom t.hom ⟨y, rfl⟩ ≫ a := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  letI : X.p.IsStronglyCartesian (t.hom ≫ X.p.map a)
      (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩) :=
    (χ.reindexLift (t.hom ≫ X.p.map a) ⟨x, rfl⟩).isStronglyCartesian
  letI : X.p.IsHomLift t.hom (χ.cartesianHom t.hom ⟨y, rfl⟩) :=
    (χ.reindexLift t.hom ⟨y, rfl⟩).isStronglyCartesian.toIsHomLift
  exact Functor.IsStronglyCartesian.fac X.p (t.hom ≫ X.p.map a)
    (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩)
    (g := 𝟙 t.left) (Category.id_comp _).symm
    (χ.cartesianHom t.hom ⟨y, rfl⟩ ≫ a)

/-- The inverse comparison is the reverse cartesian factorization. -/
theorem yonedaHomCompComponent_inv_fac (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) (t : Over (X.p.obj y)) :
    (yonedaHomCompComponent X a t).inv ≫
        ((Functor.Cleavage.ofIsFibered X.p).cartesianHom t.hom ⟨y, rfl⟩ ≫ a) =
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom
        (t.hom ≫ X.p.map a) ⟨x, rfl⟩ := by
  rw [← yonedaHomCompComponent_hom_fac X a t, Iso.inv_hom_id_assoc]

/-- The forward comparison is vertical over the domain of `t`. -/
theorem yonedaHomCompComponent_isHomLift (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) (t : Over (X.p.obj y)) :
    X.p.IsHomLift (𝟙 t.left) (yonedaHomCompComponent X a t).hom := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  letI : X.p.IsStronglyCartesian t.hom (χ.cartesianHom t.hom ⟨y, rfl⟩) :=
    (χ.reindexLift t.hom ⟨y, rfl⟩).isStronglyCartesian
  letI : X.p.IsStronglyCartesian (X.p.map a) a :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian X.p (X.p.map a) a
  letI : X.p.IsStronglyCartesian (t.hom ≫ X.p.map a)
      (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩) :=
    (χ.reindexLift (t.hom ≫ X.p.map a) ⟨x, rfl⟩).isStronglyCartesian
  exact Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift X.p
    (f := t.hom ≫ X.p.map a) (f' := t.hom ≫ X.p.map a)
    (g := Iso.refl t.left) (Category.id_comp _).symm
    (χ.cartesianHom (t.hom ≫ X.p.map a) ⟨x, rfl⟩)
    (χ.cartesianHom t.hom ⟨y, rfl⟩ ≫ a)

/-- Naturality of the cartesian comparison in the slice object. -/
theorem yonedaHomCompComponent_naturality (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) {t t' : Over (X.p.obj y)} (k : t ⟶ t') :
    (toFunctor (yonedaHom X y)).map k ≫ (yonedaHomCompComponent X a t').hom =
      (yonedaHomCompComponent X a t).hom ≫
        (toFunctor (overMap (X.p.map a) ≫ yonedaHom X x)).map k := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  letI := Functor.Cleavage.SliceSection.map_isHomLift χ ⟨y, rfl⟩ k
  letI : X.p.IsHomLift k.left
      (Functor.Cleavage.SliceSection.map χ ⟨x, rfl⟩ ((Over.map (X.p.map a)).map k)) :=
    Functor.Cleavage.SliceSection.map_isHomLift χ ⟨x, rfl⟩
      ((Over.map (X.p.map a)).map k)
  letI := yonedaHomCompComponent_isHomLift X a t
  letI := yonedaHomCompComponent_isHomLift X a t'
  letI : X.p.IsStronglyCartesian (t'.hom ≫ X.p.map a)
      (χ.cartesianHom (t'.hom ≫ X.p.map a) ⟨x, rfl⟩) :=
    (χ.reindexLift (t'.hom ≫ X.p.map a) ⟨x, rfl⟩).isStronglyCartesian
  change Functor.Cleavage.SliceSection.map χ ⟨y, rfl⟩ k ≫ _ =
    _ ≫ Functor.Cleavage.SliceSection.map χ ⟨x, rfl⟩ ((Over.map (X.p.map a)).map k)
  apply Functor.IsStronglyCartesian.ext X.p (t'.hom ≫ X.p.map a)
    (χ.cartesianHom (t'.hom ≫ X.p.map a) ⟨x, rfl⟩) k.left
  erw [Category.assoc, yonedaHomCompComponent_hom_fac, ← Category.assoc,
    Functor.Cleavage.SliceSection.map_comp_cartesian, Category.assoc]
  erw [Functor.Cleavage.SliceSection.map_comp_cartesian χ ⟨x, rfl⟩
    ((Over.map (X.p.map a)).map k)]
  exact (yonedaHomCompComponent_hom_fac X a t).symm

/-- The geometric 2-comparison for a morphism of total objects. Its components
are the two canonical cartesian factorizations. No representation is chosen. -/
def yonedaHomCompIso (X : GroupoidsOver S) {x y : X.total} (a : y ⟶ x) :
    yonedaHom X y ≅ overMap (X.p.map a) ≫ yonedaHom X x :=
  BasedFunctorIso.lift (BasedNatIso.ofComponents
    (yonedaHomCompComponent X a) (yonedaHomCompComponent_naturality X a)
    (yonedaHomCompComponent_isHomLift X a))

/-- Forward components of the packaged geometric comparison. -/
theorem yonedaHomCompIso_hom_app (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) (t : Over (X.p.obj y)) :
    (yonedaHomCompIso X a).hom.hom.app t = (yonedaHomCompComponent X a t).hom := rfl

/-- Inverse components of the packaged geometric comparison. -/
theorem yonedaHomCompIso_inv_app (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) (t : Over (X.p.obj y)) :
    (yonedaHomCompIso X a).inv.hom.app t = (yonedaHomCompComponent X a t).inv := rfl

/-- Naturality of the inverse geometric comparison. -/
theorem yonedaHomCompIso_inv_naturality (X : GroupoidsOver S)
    {x y : X.total} (a : y ⟶ x) {t t' : Over (X.p.obj y)} (k : t ⟶ t') :
    (toFunctor (overMap (X.p.map a) ≫ yonedaHom X x)).map k ≫
        (yonedaHomCompIso X a).inv.hom.app t' =
      (yonedaHomCompIso X a).inv.hom.app t ≫ (toFunctor (yonedaHom X y)).map k :=
  (yonedaHomCompIso X a).inv.hom.naturality k

/-- Restrict a total object along a morphism of schemes, using the same
selected cleavage as its Yoneda representative. -/
def restrictObj (X : GroupoidsOver S) (x : X.total) {V : Over S}
    (f : V ⟶ X.p.obj x) : X.total :=
  ((Functor.Cleavage.ofIsFibered X.p).reindexObj f ⟨x, rfl⟩).1

/-- The actual cartesian arrow from a restriction to the original object. -/
def restrictHom (X : GroupoidsOver S) (x : X.total) {V : Over S}
    (f : V ⟶ X.p.obj x) : restrictObj X x f ⟶ x :=
  (Functor.Cleavage.ofIsFibered X.p).cartesianHom f ⟨x, rfl⟩

/-- The restricted object lies over the displayed scheme. -/
theorem restrictObj_over (X : GroupoidsOver S) (x : X.total) {V : Over S}
    (f : V ⟶ X.p.obj x) : X.p.obj (restrictObj X x f) = V :=
  ((Functor.Cleavage.ofIsFibered X.p).reindexObj f ⟨x, rfl⟩).2

/-- The restriction arrow lifts exactly the given scheme morphism. -/
theorem restrictHom_isHomLift (X : GroupoidsOver S) (x : X.total) {V : Over S}
    (f : V ⟶ X.p.obj x) : X.p.IsHomLift f (restrictHom X x f) :=
  ((Functor.Cleavage.ofIsFibered X.p).reindexLift f ⟨x, rfl⟩).isStronglyCartesian.toIsHomLift

/-- Evaluate a 1-morphism `f : slice U ⟶ X` at the identity object of `U`. -/
def evalId {X : GroupoidsOver S} {U : Over S} (f : GroupoidsOver.slice U ⟶ X) : X.total :=
  Functor.Fiber.fiberInclusion.obj
    ((FiberedCategoryOver.Groupoids.fiberFunctor f U).obj
      (BasedCategory.Yoneda.Identity.fiberObj U))

/-- `evalId f` is the image of the identity slice object under the fiber functor
of `f`. -/
theorem evalId_eq {X : GroupoidsOver S} {U : Over S} (f : GroupoidsOver.slice U ⟶ X) :
    evalId f =
      Functor.Fiber.fiberInclusion.obj
        ((FiberedCategoryOver.Groupoids.fiberFunctor f U).obj
          (BasedCategory.Yoneda.Identity.fiberObj U)) :=
  rfl

end AlgebraicGeometry.GroupoidsOver

