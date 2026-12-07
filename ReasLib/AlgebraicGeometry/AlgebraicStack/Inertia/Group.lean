module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable.Computations
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SpacesOver.Cartesian

/-!
# Group-object structure on relative inertia

Relative inertia of a morphism of algebraic stacks is a group object in the
homotopy 1-category of morphisms representable by algebraic spaces, with unit
the identity section, multiplication by conjugation-composition of fibre
automorphisms, and inversion of fibre automorphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.RelativeInertia
open AlgebraicGeometry.SpacesOver
open scoped Bicategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeInertia

open FiberedCategoryOver.Groupoids.RelativeInertia
open AlgebraicGeometry.SpacesOver

/-- The relative inertia morphism `I_{X/Y} ⟶ X`, as an object of `SpacesOver X`. -/
def asSpacesOver {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : SpacesOver X :=
  SpacesOver.mk (forget.{u + 1, u, u, u + 1} f)
    (Groupoids.Hom.LocallyOfFiniteType.relativelyRepresentable _)

/-- The domain of `asSpacesOver f` is the relative inertia stack of `f`. -/
theorem asSpacesOver_left {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    SpacesOver.left (asSpacesOver f) = relativeInertia f := rfl

/-- The structural morphism of `asSpacesOver f` is the relative-inertia forgetful
morphism. -/
theorem asSpacesOver_hom {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    SpacesOver.hom (asSpacesOver f) = forget.{u + 1, u, u, u + 1} f := rfl

/-- Packaged relative inertia has algebraic-stack domain, and its structure map
to `X` is representable by algebraic spaces. -/
theorem asSpacesOver_spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    AlgebraicStack (SpacesOver.left (asSpacesOver f)) ∧
      relativelyRepresentableByAlgebraicSpaces (SpacesOver.hom (asSpacesOver f)) := by
  exact SpacesOver.spec (asSpacesOver f)

/-- Relative inertia as an object of the homotopy 1-category of algebraic-space
representable morphisms to `X`. -/
def asHomotopy {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    Bicategory.HomotopyCategory (SpacesOver X) :=
  Bicategory.HomotopyCategory.mk (asSpacesOver f)

/-- The underlying `SpacesOver` object of `asHomotopy f` is `asSpacesOver f`. -/
theorem asHomotopy_as {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    (asHomotopy f).as = asSpacesOver f := rfl



/-- The chosen 2-fibre product `I_{X/Y} ×_X I_{X/Y}`. -/
abbrev inertiaApex {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : GroupoidsOver S :=
  TwoFibreProduct.apex.{u + 1, u, u + 1, u}
    (forget.{u + 1, u, u, u + 1} f) (forget.{u + 1, u, u, u + 1} f)

section GroupImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The conjugation-composition automorphism has neutral image. -/
private theorem Implementation.compositionObj_mem {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (P : (inertiaApex f).total) :
    (toFunctor f).mapAut (BasedCategory.PseudoPullback.fstObj P).obj
      (let α := (BasedCategory.PseudoPullback.fstObj P).aut
      let α' := (BasedCategory.PseudoPullback.sndObj P).aut
      let β := BasedCategory.PseudoPullback.comparisonIsoApp P
      ((β.trans α').trans β.symm).trans α) = 1 := by
  apply Iso.ext
  change (toFunctor f).map
    ((((BasedCategory.PseudoPullback.comparisonIsoApp P).hom ≫
      (BasedCategory.PseudoPullback.sndObj P).aut.hom) ≫
      (BasedCategory.PseudoPullback.comparisonIsoApp P).inv) ≫
      (BasedCategory.PseudoPullback.fstObj P).aut.hom) = 𝟙 _
  simp only [Functor.map_comp]
  erw [CategoryTheory.RelativeInertia.mapAut_hom (BasedCategory.PseudoPullback.fstObj P),
    CategoryTheory.RelativeInertia.mapAut_hom (BasedCategory.PseudoPullback.sndObj P)]
  erw [Category.comp_id, Category.comp_id]
  exact ((toFunctor f).mapIso (BasedCategory.PseudoPullback.comparisonIsoApp P)).hom_inv_id

/-- The total object of relative-inertia multiplication, sending a 2-fibre-product
object `((x, α), (x', α'), β)` to `(x, α ∘ β⁻¹ ∘ α' ∘ β)`. -/
def compositionObj {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (P : (inertiaApex f).total) : CategoryTheory.RelativeInertia (toFunctor f) :=
  let α := (BasedCategory.PseudoPullback.fstObj P).aut
  let α' := (BasedCategory.PseudoPullback.sndObj P).aut
  let β := BasedCategory.PseudoPullback.comparisonIsoApp P
  CategoryTheory.RelativeInertia.mk
    (CategoryTheory.Inertia.mk (BasedCategory.PseudoPullback.fstObj P).obj
      (((β.trans α').trans β.symm).trans α)) (Implementation.compositionObj_mem f P)

/-- The first component arrow intertwines the multiplied automorphisms. -/
private theorem Implementation.compositionMap_naturality {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {P Q : (inertiaApex f).total} (φ : P ⟶ Q) :
    (compositionObj f P).aut.hom ≫ (CategoryTheory.RelativeInertia.hom
        (X := BasedCategory.PseudoPullback.fstObj P)
        (Y := BasedCategory.PseudoPullback.fstObj Q)
        (BasedCategory.PseudoPullback.fstMap φ)) =
      (CategoryTheory.RelativeInertia.hom
        (X := BasedCategory.PseudoPullback.fstObj P)
        (Y := BasedCategory.PseudoPullback.fstObj Q)
        (BasedCategory.PseudoPullback.fstMap φ)) ≫ (compositionObj f Q).aut.hom := by
  have hfst := CategoryTheory.RelativeInertia.hom.naturality (toFunctor f)
    (BasedCategory.PseudoPullback.fstMap φ)
  have hsnd := CategoryTheory.RelativeInertia.hom.naturality (toFunctor f)
    (BasedCategory.PseudoPullback.sndMap φ)
  have hβ := BasedCategory.PseudoPullback.comparisonIsoApp.naturality
    (toBasedFunctor (forget f)) (toBasedFunctor (forget f)) φ
  have hβinv := BasedCategory.PseudoPullback.comparisonIsoApp.invNaturality
    (toBasedFunctor (forget f)) (toBasedFunctor (forget f)) φ
  change ((((BasedCategory.PseudoPullback.comparisonIsoApp P).hom ≫
      (BasedCategory.PseudoPullback.sndObj P).aut.hom) ≫
      (BasedCategory.PseudoPullback.comparisonIsoApp P).inv) ≫
      (BasedCategory.PseudoPullback.fstObj P).aut.hom) ≫ _ =
    CategoryTheory.RelativeInertia.hom (BasedCategory.PseudoPullback.fstMap φ) ≫
      ((((BasedCategory.PseudoPullback.comparisonIsoApp Q).hom ≫
        (BasedCategory.PseudoPullback.sndObj Q).aut.hom) ≫
        (BasedCategory.PseudoPullback.comparisonIsoApp Q).inv) ≫
        (BasedCategory.PseudoPullback.fstObj Q).aut.hom)
  simp only [Category.assoc] at *
  erw [hfst, ← Category.assoc (BasedCategory.PseudoPullback.comparisonIsoApp P).inv,
    hβinv]
  repeat' erw [Category.assoc]
  erw [← Category.assoc (BasedCategory.PseudoPullback.sndObj P).aut.hom, hsnd]
  repeat' erw [Category.assoc]
  erw [← Category.assoc (BasedCategory.PseudoPullback.comparisonIsoApp P).hom, ← hβ]
  repeat' erw [Category.assoc]
  rfl

/-- The total morphism of relative-inertia multiplication. -/
def compositionMap {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {P Q : (inertiaApex f).total} (φ : P ⟶ Q) :
    compositionObj f P ⟶ compositionObj f Q :=
  CategoryTheory.RelativeInertia.homMk (F := toFunctor f)
    (CategoryTheory.RelativeInertia.hom
      (X := BasedCategory.PseudoPullback.fstObj P)
      (Y := BasedCategory.PseudoPullback.fstObj Q)
      (BasedCategory.PseudoPullback.fstMap φ))
    (Implementation.compositionMap_naturality f φ)

/-- Multiplication preserves identity arrows. -/
private theorem Implementation.compositionFunctor_map_id {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (P : (inertiaApex f).total) :
    compositionMap f (𝟙 P) = 𝟙 (compositionObj f P) := by
  apply CategoryTheory.RelativeInertia.hom_ext
  rfl

/-- Multiplication preserves composition of arrows. -/
private theorem Implementation.compositionFunctor_map_comp {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {P Q R : (inertiaApex f).total} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    compositionMap f (φ ≫ ψ) = compositionMap f φ ≫ compositionMap f ψ := by
  apply CategoryTheory.RelativeInertia.hom_ext
  rfl

/-- The total functor of relative-inertia multiplication. -/
def compositionFunctor {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    (inertiaApex f).total ⥤ CategoryTheory.RelativeInertia (toFunctor f) where
  obj := compositionObj f
  map := compositionMap f
  map_id := Implementation.compositionFunctor_map_id f
  map_comp := Implementation.compositionFunctor_map_comp f

/-- Multiplication preserves the projection to the base scheme. -/
private theorem Implementation.composition_comm {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    compositionFunctor f ⋙ (relativeInertia f).p = (inertiaApex f).p := by
  exact (BasedCategory.PseudoPullback.fst
    (toBasedFunctor (forget f)) (toBasedFunctor (forget f))).w

/-- Multiplication `I_{X/Y} ×_X I_{X/Y} ⟶ I_{X/Y}` of relative inertia. -/
def composition {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    inertiaApex f ⟶ relativeInertia f :=
  ofBasedFunctor
    { toFunctor := compositionFunctor f
      w := Implementation.composition_comm f }

/-- Multiplication of relative inertia retains the underlying object of the first
factor. -/
theorem composition_obj {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (P : (inertiaApex f).total) :
    ((toFunctor (composition f)).obj P).obj =
      (BasedCategory.PseudoPullback.fstObj P).obj := rfl

/-- Multiplication of relative inertia sends `((x, α), (x', α'), β)` to the
automorphism `α ∘ β⁻¹ ∘ α' ∘ β`. -/
theorem composition_aut {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (P : (inertiaApex f).total) :
    ((toFunctor (composition f)).obj P).aut =
      let α := (BasedCategory.PseudoPullback.fstObj P).aut
      let α' := (BasedCategory.PseudoPullback.sndObj P).aut
      let β := BasedCategory.PseudoPullback.comparisonIsoApp P
      ((β.trans α').trans β.symm).trans α := rfl

/-- The object component of `composition f ≫ forget f` agrees with `fst ≫ forget f`. -/
def composition_comp_forget_app {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (a : (inertiaApex f).total) :
    (toFunctor
        (composition f ≫ forget.{u + 1, u, u, u + 1} f)).obj a ≅
      (toFunctor
        (TwoFibreProduct.fst.{u + 1, u, u + 1, u}
            (forget.{u + 1, u, u, u + 1} f)
            (forget.{u + 1, u, u, u + 1} f) ≫
          forget.{u + 1, u, u, u + 1} f)).obj a :=
  Iso.refl ((BasedCategory.PseudoPullback.fstObj a).obj)

/-- The structural comparison is natural in total-category arrows. -/
private theorem Implementation.composition_comp_forget_naturality {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {a b : (inertiaApex f).total} (φ : a ⟶ b) :
    (toFunctor (composition f ≫ forget.{u + 1, u, u, u + 1} f)).map φ ≫ (composition_comp_forget_app f b).hom =
      (composition_comp_forget_app f a).hom ≫ (toFunctor (TwoFibreProduct.fst.{u + 1, u, u + 1, u} (forget.{u + 1, u, u, u + 1} f) (forget.{u + 1, u, u, u + 1} f) ≫ forget.{u + 1, u, u, u + 1} f)).map φ := by
  change CategoryTheory.RelativeInertia.hom
      (BasedCategory.PseudoPullback.fstMap φ) ≫ 𝟙 _ =
    𝟙 _ ≫ CategoryTheory.RelativeInertia.hom
      (BasedCategory.PseudoPullback.fstMap φ)
  simp only [Category.comp_id, Category.id_comp]

/-- The structural comparison is vertical over the base. -/
private theorem Implementation.composition_comp_forget_isHomLift {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (a : (inertiaApex f).total) :
    X.p.IsHomLift (𝟙 ((inertiaApex f).p.obj a)) (composition_comp_forget_app f a).hom := by
  apply CategoryTheory.IsHomLift.id
  exact (BasedCategory.PseudoPullback.fiberObj a).fst.2

/-- The comparison isomorphism `composition f ≫ forget f ≅ fst ≫ forget f`. -/
def composition_comp_forget_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    composition f ≫ forget.{u + 1, u, u, u + 1} f ≅
      TwoFibreProduct.fst.{u + 1, u, u + 1, u}
          (forget.{u + 1, u, u, u + 1} f)
          (forget.{u + 1, u, u, u + 1} f) ≫
        forget.{u + 1, u, u, u + 1} f :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents (composition_comp_forget_app f)
      (Implementation.composition_comp_forget_naturality f)
      (Implementation.composition_comp_forget_isHomLift f))

/-- The inverse automorphism has neutral image. -/
private theorem Implementation.invObj_mem {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (ξ : CategoryTheory.RelativeInertia (toFunctor f)) :
    (toFunctor f).mapAut ξ.obj ξ.aut⁻¹ = 1 := by
  rw [map_inv, CategoryTheory.RelativeInertia.mapAut_eq_one, inv_one]

/-- The total object of relative-inertia inversion, sending `(x, α)` to
`(x, α⁻¹)`. -/
def invObj {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (ξ : CategoryTheory.RelativeInertia (toFunctor f)) :
    CategoryTheory.RelativeInertia (toFunctor f) :=
  CategoryTheory.RelativeInertia.mk (CategoryTheory.Inertia.mk ξ.obj ξ.aut⁻¹)
    (Implementation.invObj_mem f ξ)

/-- The underlying arrow intertwines the inverse automorphisms. -/
private theorem Implementation.invMap_naturality {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {ξ ξ' : CategoryTheory.RelativeInertia (toFunctor f)} (φ : ξ ⟶ ξ') :
    (invObj f ξ).aut.hom ≫ (CategoryTheory.RelativeInertia.hom (X := ξ) (Y := ξ') φ) =
      (CategoryTheory.RelativeInertia.hom (X := ξ) (Y := ξ') φ) ≫ (invObj f ξ').aut.hom := by
  exact CategoryTheory.RelativeInertia.hom.invNaturality (toFunctor f) φ

/-- The total morphism of relative-inertia inversion. -/
def invMap {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {ξ ξ' : CategoryTheory.RelativeInertia (toFunctor f)} (φ : ξ ⟶ ξ') :
    invObj f ξ ⟶ invObj f ξ' :=
  CategoryTheory.RelativeInertia.homMk (F := toFunctor f)
    (CategoryTheory.RelativeInertia.hom (X := ξ) (Y := ξ') φ)
    (Implementation.invMap_naturality f φ)

/-- Inversion preserves identity arrows. -/
private theorem Implementation.invFunctor_map_id {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (ξ : CategoryTheory.RelativeInertia (toFunctor f)) :
    invMap f (𝟙 ξ) = 𝟙 (invObj f ξ) := by
  apply CategoryTheory.RelativeInertia.hom_ext
  rfl

/-- Inversion preserves composition of arrows. -/
private theorem Implementation.invFunctor_map_comp {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {ξ ξ' ξ'' : CategoryTheory.RelativeInertia (toFunctor f)}
    (φ : ξ ⟶ ξ') (ψ : ξ' ⟶ ξ'') :
    invMap f (φ ≫ ψ) = invMap f φ ≫ invMap f ψ := by
  apply CategoryTheory.RelativeInertia.hom_ext
  rfl

/-- The total functor of relative-inertia inversion. -/
def invFunctor {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    CategoryTheory.RelativeInertia (toFunctor f) ⥤
      CategoryTheory.RelativeInertia (toFunctor f) where
  obj := invObj f
  map := invMap f
  map_id := Implementation.invFunctor_map_id f
  map_comp := Implementation.invFunctor_map_comp f

/-- Inversion preserves the projection to the base scheme. -/
private theorem Implementation.inv_comm {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    invFunctor f ⋙ (relativeInertia f).p = (relativeInertia f).p := rfl

/-- Inversion `I_{X/Y} ⟶ I_{X/Y}` of relative inertia. -/
def inv {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    relativeInertia f ⟶ relativeInertia f :=
  ofBasedFunctor
    { toFunctor := invFunctor f
      w := Implementation.inv_comm f }

/-- Inversion of relative inertia retains the underlying object. -/
theorem inv_obj_eq {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (ξ : CategoryTheory.RelativeInertia (toFunctor f)) :
    (invObj f ξ).obj = ξ.obj := rfl

/-- Inversion of relative inertia sends `(x, α)` to `(x, α⁻¹)`. -/
theorem inv_aut {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (ξ : CategoryTheory.RelativeInertia (toFunctor f)) :
    (invObj f ξ).aut = ξ.aut⁻¹ := rfl

/-- The object component of `inv f ≫ forget f` agrees with `forget f`. -/
def inv_comp_forget_app {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (ξ : (relativeInertia f).total) :
    (toFunctor (inv f ≫ forget.{u + 1, u, u, u + 1} f)).obj ξ ≅
      (toFunctor (forget.{u + 1, u, u, u + 1} f)).obj ξ :=
  Iso.refl ((toFunctor (forget.{u + 1, u, u, u + 1} f)).obj ξ)

/-- The structural comparison is natural in total-category arrows. -/
private theorem Implementation.inv_comp_forget_naturality {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    {a b : (relativeInertia f).total} (φ : a ⟶ b) :
    (toFunctor (inv f ≫ forget.{u + 1, u, u, u + 1} f)).map φ ≫ (inv_comp_forget_app f b).hom =
      (inv_comp_forget_app f a).hom ≫ (toFunctor (forget.{u + 1, u, u, u + 1} f)).map φ := by
  change CategoryTheory.RelativeInertia.hom φ ≫ 𝟙 _ =
    𝟙 _ ≫ CategoryTheory.RelativeInertia.hom φ
  simp only [Category.comp_id, Category.id_comp]

/-- The structural comparison is vertical over the base. -/
private theorem Implementation.inv_comp_forget_isHomLift {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (a : (relativeInertia f).total) :
    X.p.IsHomLift (𝟙 ((relativeInertia f).p.obj a)) (inv_comp_forget_app f a).hom := by
  change X.p.IsHomLift (𝟙 (X.p.obj a.obj)) (𝟙 a.obj)
  infer_instance

/-- The comparison isomorphism `inv f ≫ forget f ≅ forget f`. -/
def inv_comp_forget_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    inv f ≫ forget.{u + 1, u, u, u + 1} f ≅
      forget.{u + 1, u, u, u + 1} f :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents (inv_comp_forget_app f)
      (Implementation.inv_comp_forget_naturality f)
      (Implementation.inv_comp_forget_isHomLift f))

/-- The comparison isomorphism `identitySection f ≫ forget f ≅ 𝟙 X`. -/
def identitySection_comp_forget_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    identitySection.{u + 1, u, u, u + 1} f ≫
        forget.{u + 1, u, u, u + 1} f ≅
      𝟙 X :=
  eqToIso (identitySection.comp_forget f)

/-- The unit 1-morphism `X ⟶ I_{X/Y}` in `SpacesOver X`. -/
def oneHom {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    SpacesOver.id X ⟶ asSpacesOver f :=
  SpacesOver.homMk (identitySection.{u + 1, u, u, u + 1} f)
    (identitySection_comp_forget_iso f).symm

/-- The multiplication 1-morphism of relative inertia in `SpacesOver X`. -/
def mulHom {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    tensor (asSpacesOver f) (asSpacesOver f) ⟶ asSpacesOver f :=
  SpacesOver.homMk (composition f) (composition_comp_forget_iso f).symm

/-- The inversion 1-morphism of relative inertia in `SpacesOver X`. -/
def invHom {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    asSpacesOver f ⟶ asSpacesOver f :=
  SpacesOver.homMk (inv f) (inv_comp_forget_iso f).symm

open scoped MonoidalCategory

/-- The identity section is a left unit for multiplication. -/
private theorem Implementation.group_one_mul {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    (Bicategory.HomotopyCategory.mkHom (oneHom f)) ▷ (asHomotopy f) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) = (λ_ (asHomotopy f)).hom := sorry

/-- Multiplication of relative inertia is associative. -/
private theorem Implementation.group_mul_assoc {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    ((Bicategory.HomotopyCategory.mkHom (mulHom f)) ▷ (asHomotopy f)) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) =
      (α_ (asHomotopy f) (asHomotopy f) (asHomotopy f)).hom ≫ ((asHomotopy f) ◁ (Bicategory.HomotopyCategory.mkHom (mulHom f))) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) := sorry

/-- Inversion is a left inverse for multiplication. -/
private theorem Implementation.group_left_inv {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    CartesianMonoidalCategory.lift (Bicategory.HomotopyCategory.mkHom (invHom f)) (𝟙 (asHomotopy f)) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) =
      CartesianMonoidalCategory.toUnit (asHomotopy f) ≫ Bicategory.HomotopyCategory.mkHom (oneHom f) := sorry

/-- The identity section is a right unit for multiplication. -/
private theorem Implementation.group_mul_one {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    (asHomotopy f) ◁ (Bicategory.HomotopyCategory.mkHom (oneHom f)) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) = (ρ_ (asHomotopy f)).hom := by
  open CartesianMonoidalCategory in
  let H := asHomotopy f
  let A := H ⊗ 𝟙_ (Bicategory.HomotopyCategory (SpacesOver X))
  let m : H ⊗ H ⟶ H := Bicategory.HomotopyCategory.mkHom (mulHom f)
  let e : 𝟙_ (Bicategory.HomotopyCategory (SpacesOver X)) ⟶ H := Bicategory.HomotopyCategory.mkHom (oneHom f)
  let i : H ⟶ H := Bicategory.HomotopyCategory.mkHom (invHom f)
  change H ◁ e ≫ m = (ρ_ H).hom
  have ha : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m :=
    Implementation.group_mul_assoc f
  have he : e ▷ H ≫ m = (λ_ H).hom := Implementation.group_one_mul f
  have hi : lift i (𝟙 H) ≫ m = toUnit H ≫ e := Implementation.group_left_inv f
  letI : Mul (A ⟶ H) := ⟨fun g h => lift g h ≫ m⟩
  letI : One (A ⟶ H) := ⟨toUnit A ≫ e⟩
  letI : Inv (A ⟶ H) := ⟨fun g => g ≫ i⟩
  have hassoc : ∀ g h k : A ⟶ H, (g * h) * k = g * (h * k) := by
    intro g g' k
    change lift (lift g g' ≫ m) k ≫ m = lift g (lift g' k ≫ m) ≫ m
    have h := congrArg (fun t => lift (lift g g') k ≫ t)
      ha
    simpa only [lift_whiskerRight_assoc,
      lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc] using h
  have hone : ∀ g : A ⟶ H, 1 * g = g := by
    intro g
    change lift (toUnit A ≫ e) g ≫ m = g
    have h := congrArg (fun t => lift (toUnit A) g ≫ t)
      he
    simpa only [lift_whiskerRight_assoc, lift_leftUnitor_hom] using h
  have hinv : ∀ g : A ⟶ H, g⁻¹ * g = 1 := by
    intro g
    change lift (g ≫ i) g ≫ m = toUnit A ≫ e
    calc
      _ = (g ≫ lift i (𝟙 H)) ≫ m := by simp
      _ = _ := by
        rw [Category.assoc, hi]
        rw [← Category.assoc, comp_toUnit]
  letI : Group (A ⟶ H) := Group.ofLeftAxioms hassoc hone hinv
  have h := mul_one (fst H (𝟙_ (Bicategory.HomotopyCategory (SpacesOver X))))
  change lift (fst H _) (toUnit A ≫ e) ≫ m = fst H _ at h
  rw [show toUnit A = snd H (𝟙_ (Bicategory.HomotopyCategory (SpacesOver X)))
    from toUnit_unique _ _] at h
  have ht : lift (fst H _) (snd H _ ≫ e) = H ◁ e := by
    ext <;> simp
  rw [ht] at h
  simpa only [rightUnitor_hom] using h

/-- Inversion is a right inverse for multiplication. -/
private theorem Implementation.group_right_inv {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    CartesianMonoidalCategory.lift (𝟙 (asHomotopy f)) (Bicategory.HomotopyCategory.mkHom (invHom f)) ≫ Bicategory.HomotopyCategory.mkHom (mulHom f) =
      CartesianMonoidalCategory.toUnit (asHomotopy f) ≫ Bicategory.HomotopyCategory.mkHom (oneHom f) := by
  let H := asHomotopy f
  let i := Bicategory.HomotopyCategory.mkHom (invHom f)
  letI : MonObj H :=
    { one := Bicategory.HomotopyCategory.mkHom (oneHom f)
      mul := Bicategory.HomotopyCategory.mkHom (mulHom f)
      one_mul := Implementation.group_one_mul f
      mul_one := Implementation.group_mul_one f
      mul_assoc := Implementation.group_mul_assoc f }
  letI : Group (H ⟶ H) :=
    { CategoryTheory.Hom.monoid with
      inv := fun g => g ≫ i
      inv_mul_cancel := fun g => by
        change CartesianMonoidalCategory.lift (g ≫ i) g ≫ μ[H] =
          CartesianMonoidalCategory.toUnit H ≫ η[H]
        calc
          _ = (g ≫ CartesianMonoidalCategory.lift i (𝟙 H)) ≫ μ[H] := by simp
          _ = _ := by
            erw [Category.assoc, Implementation.group_left_inv f]
            exact (Category.assoc _ _ _).symm.trans
              (congrArg (fun k => k ≫ Bicategory.HomotopyCategory.mkHom (oneHom f))
                (CartesianMonoidalCategory.comp_toUnit g)) }
  have h := mul_inv_cancel (𝟙 H : H ⟶ H)
  change CartesianMonoidalCategory.lift (𝟙 H) (𝟙 H ≫ i) ≫
      Bicategory.HomotopyCategory.mkHom (mulHom f) =
    CartesianMonoidalCategory.toUnit H ≫
      Bicategory.HomotopyCategory.mkHom (oneHom f) at h
  simpa only [Category.id_comp] using h

/-- Relative inertia of a morphism of algebraic stacks is a group object among
algebraic-space-representable morphisms to the source stack, with composition of
fibre automorphisms as multiplication and the identity section as unit. -/
instance instGrpObj {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    GrpObj (asHomotopy f) where
  one := Bicategory.HomotopyCategory.mkHom (oneHom f)
  mul := Bicategory.HomotopyCategory.mkHom (mulHom f)
  inv := Bicategory.HomotopyCategory.mkHom (invHom f)
  one_mul := Implementation.group_one_mul f
  mul_one := Implementation.group_mul_one f
  mul_assoc := Implementation.group_mul_assoc f
  left_inv := Implementation.group_left_inv f
  right_inv := Implementation.group_right_inv f

end GroupImplementation

end AlgebraicGeometry.AlgebraicStack.RelativeInertia
