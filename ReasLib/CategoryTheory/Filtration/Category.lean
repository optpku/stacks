module

public import ReasLib.CategoryTheory.Filtration.Morphism
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import ReasLib.CategoryTheory.GradedObject.Instances

/-!
# Category of Filtered Objects

The filtered objects in `C` form a category with the filtration-preserving morphisms.
The forgetful functor to `C` is faithful.
-/

open scoped ZeroObject
@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject

/-- The category structure on filtered objects with filtration-preserving morphisms. -/
@[reducible] def categoryStructure : Category (DecreasingFilteredObject C) where
  Hom X Y := DecreasingFilteredObject.Hom X Y
  id X := Hom.id X
  comp f g := Hom.comp f g
  id_comp := id_comp_eq
  comp_id := comp_id_eq
  assoc := assoc_eq

/-- The canonical category of filtered objects over `C`. -/
instance instCategory : Category (DecreasingFilteredObject C) := categoryStructure

/-- The underlying morphism of a filtered identity is the ambient identity. -/
@[simp] theorem id_hom (X : DecreasingFilteredObject C) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

/-- The underlying morphism of a filtered composite is the composite of the underlying morphisms. -/
@[simp] theorem comp_hom {X Y Z : DecreasingFilteredObject C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The forgetful functor from filtered objects to the ambient category. -/
def forget : DecreasingFilteredObject C ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- Evaluating the forgetful functor on a filtered object gives its underlying object. -/
@[simp]
theorem forget_obj (X : DecreasingFilteredObject C) : forget.obj X = X.obj := sorry

/-- Evaluating the forgetful functor on a filtered morphism gives its underlying morphism. -/
@[simp]
theorem forget_map {X Y : DecreasingFilteredObject C} (f : X ⟶ Y) : forget.map f = f.hom := sorry

/-- The forgetful functor from filtered objects is faithful. -/
@[instance] theorem forget_faithful : Functor.Faithful (forget (C := C)) :=
  { map_injective := fun {_ _} _ _ h => DecreasingFilteredObject.Hom.ext h }

variable {X Y : DecreasingFilteredObject C}

/-- A filtered morphism is an epimorphism if its underlying morphism is an epimorphism. -/
@[instance] theorem epi_of_epi_hom (f : X ⟶ Y) [Epi f.hom] : Epi f :=
  (forget : DecreasingFilteredObject C ⥤ C).epi_of_epi_map (by simpa)

/-- A filtered morphism is a monomorphism if its underlying morphism is a monomorphism. -/
@[instance] theorem mono_of_mono_hom (f : X ⟶ Y) [Mono f.hom] : Mono f :=
  (forget : DecreasingFilteredObject C ⥤ C).mono_of_mono_map (by simpa)

section ZeroMorphisms

variable [HasZeroMorphisms C]

theorem zero_preserves (X Y : DecreasingFilteredObject C) (i : ℤ) :
    (Y.filtration.stage i).Factors
      ((X.filtration.stage i).arrow ≫ (0 : X.obj ⟶ Y.obj)) := by
  simpa using
    (Subobject.factors_zero : (Y.filtration.stage i).Factors
      (0 : (X.filtration.stage i : C) ⟶ Y.obj))

instance {X Y : DecreasingFilteredObject C} : Zero (X ⟶ Y) where
  zero := { hom := 0, preserves := zero_preserves X Y }

@[simp] theorem zero_hom {X Y : DecreasingFilteredObject C} :
    (0 : X ⟶ Y).hom = 0 := rfl

instance (priority := 100) : HasZeroMorphisms (DecreasingFilteredObject C) where
  zero X Y := inferInstance
  comp_zero {X Y} f Z := by
    exact DecreasingFilteredObject.forget.map_injective <| by
      change f.hom ≫ 0 = 0
      simp
  zero_comp X {Y Z} f := by
    exact DecreasingFilteredObject.forget.map_injective <| by
      change (0 : X.obj ⟶ Y.obj) ≫ f.hom = 0
      simp

end ZeroMorphisms

noncomputable section


variable {C : Type u} [Category.{v} C]


/-! ## The stage functor -/

namespace Stage

/-- The `p`-th filtration-stage functor on filtered objects. -/
@[stacks 0121 "filtration stage functor"]
def functor (p : ℤ) : DecreasingFilteredObject C ⥤ C where
  obj A := A.stage p
  map f := f.stageMap p
  map_id A := Hom.stageMap_id A p
  map_comp f g := Hom.stageMap_comp f g p

/-- Evaluation of the stage functor on objects. -/
@[simp]
theorem functor_obj (A : DecreasingFilteredObject C) (p : ℤ) :
    (functor p).obj A = A.filtration.stage p := rfl

/-- Evaluation of the stage functor on morphisms. -/
@[simp]
theorem functor_map {A B : DecreasingFilteredObject C} (f : A ⟶ B) (p : ℤ) :
    (functor p).map f = f.stageMap p := rfl

/-- The canonical inclusion of the `p`-th stage into the underlying object, functorially. -/
@[stacks 0121 "stage inclusion"]
def toForget (p : ℤ) :
    (functor p : DecreasingFilteredObject C ⥤ C) ⟶
      (DecreasingFilteredObject.forget : DecreasingFilteredObject C ⥤ C) where
  app A := (A.filtration.stage p).arrow
  naturality := fun {_ _} f ↦ Hom.stageMap_arrow f p

namespace Comparison

/-- A filtered morphism commutes with the comparison from its `q`-th stage to its `p`-th stage. -/
theorem naturality {A B : DecreasingFilteredObject C} (f : A ⟶ B) {p q : ℤ}
    (hpq : p ≤ q) :
    A.filtration.inclusion hpq ≫ f.stageMap p =
      f.stageMap q ≫ B.filtration.inclusion hpq := by
  apply (cancel_mono (B.filtration.stage p).arrow).1
  simp only [Category.assoc, Hom.stageMap_arrow, IndexedFiltration.inclusion_arrow]
  simp only [← Category.assoc, IndexedFiltration.inclusion_arrow]

end Comparison

/-- For `p ≤ q`, the `q`-th stage functor maps naturally to the `p`-th stage functor. -/
@[stacks 0121 "stage comparison"]
def mapOfLE {p q : ℤ} (hpq : p ≤ q) :
    (functor q : DecreasingFilteredObject C ⥤ C) ⟶ functor p where
  app A := A.filtration.inclusion hpq
  naturality := fun {_ _} f ↦ (Comparison.naturality f hpq).symm

namespace Comparison

/-- Successive stage comparisons compose to the direct comparison. -/
theorem comp {p q r : ℤ} (hpq : p ≤ q) (hqr : q ≤ r) :
    (mapOfLE hqr : (functor r : DecreasingFilteredObject C ⥤ C) ⟶ functor q) ≫
      mapOfLE hpq = mapOfLE (hpq.trans hqr) := by
  apply NatTrans.ext
  funext A
  exact A.filtration.inclusion_trans hpq hqr

/-- The comparison `F^q A ⟶ F^p A` followed by inclusion into `A` is the inclusion `F^q A ⟶ A`. -/
theorem comp_toForget {p q : ℤ} (hpq : p ≤ q) :
    (mapOfLE hpq : (functor q : DecreasingFilteredObject C ⥤ C) ⟶ functor p) ≫
      toForget p = toForget q := by
  apply NatTrans.ext
  funext A
  exact A.filtration.inclusion_arrow hpq

end Comparison

end Stage

/-! ## Zero-morphism preservation -/

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- The induced map on a filtration stage preserves zero morphisms. -/
theorem Hom.stageMap_zero (X Y : DecreasingFilteredObject C) (p : ℤ) :
    (0 : X ⟶ Y).stageMap p = 0 := by
  apply (cancel_mono (Y.filtration.stage p).arrow).1
  simp only [Hom.stageMap_arrow, zero_hom, comp_zero, zero_comp]

instance (p : ℤ) : ((Stage.functor p : DecreasingFilteredObject C ⥤ C)).PreservesZeroMorphisms where
  map_zero X Y := Hom.stageMap_zero X Y p

instance : ((DecreasingFilteredObject.forget : DecreasingFilteredObject C ⥤ C)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end ZeroMorphisms



/-! ## The quotient functor -/

section Quotients

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The quotient object `A / F^p A`. -/
abbrev quotient (A : DecreasingFilteredObject C) (p : ℤ) : C :=
  cokernel (A.filtration.stage p).arrow

namespace Hom

variable {X Y Z : DecreasingFilteredObject C}

/-- The map induced by a filtered morphism on the quotients `A / F^p A ⟶ B / F^p B`. -/
abbrev quotientMap (f : X ⟶ Y) (p : ℤ) : X.quotient p ⟶ Y.quotient p :=
  cokernel.map (X.filtration.stage p).arrow (Y.filtration.stage p).arrow
    (f.stageMap p) f.hom (Hom.stageMap_arrow f p).symm

/-- The map on quotients commutes with the cokernel projections. -/
theorem quotientMap_comm (f : X ⟶ Y) (p : ℤ) :
    cokernel.π (X.filtration.stage p).arrow ≫ f.quotientMap p =
      f.hom ≫ cokernel.π (Y.filtration.stage p).arrow := by
  simp [quotientMap]

/-- The induced map on quotients preserves identities. -/
theorem quotientMap_id (X : DecreasingFilteredObject C) (p : ℤ) :
    (𝟙 X : X ⟶ X).quotientMap p = 𝟙 (X.quotient p) := by
  apply (cancel_epi (cokernel.π (X.filtration.stage p).arrow)).1
  simp [quotientMap]

/-- The induced map on quotients preserves composition. -/
theorem quotientMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℤ) :
    (f ≫ g).quotientMap p = f.quotientMap p ≫ g.quotientMap p := by
  apply (cancel_epi (cokernel.π (X.filtration.stage p).arrow)).1
  simp [quotientMap, Category.assoc]

/-- The induced map on quotients preserves zero morphisms. -/
theorem quotientMap_zero (X Y : DecreasingFilteredObject C) (p : ℤ) :
    (0 : X ⟶ Y).quotientMap p = 0 := by
  apply (cancel_epi (cokernel.π (X.filtration.stage p).arrow)).1
  simp [quotientMap]

end Hom

/-- The quotient-by-`F^p` functor on filtered objects. -/
@[stacks 0121 "quotient by a filtration stage"]
def quotientFunctor (p : ℤ) : DecreasingFilteredObject C ⥤ C where
  obj A := A.quotient p
  map f := f.quotientMap p
  map_id A := Hom.quotientMap_id A p
  map_comp f g := Hom.quotientMap_comp f g p

/-- Evaluation of the quotient functor on objects. -/
@[simp]
theorem quotientFunctor_obj (A : DecreasingFilteredObject C) (p : ℤ) :
    (quotientFunctor p).obj A = A.quotient p := rfl

/-- Evaluation of the quotient functor on morphisms. -/
@[simp]
theorem quotientFunctor_map {A B : DecreasingFilteredObject C} (f : A ⟶ B) (p : ℤ) :
    (quotientFunctor p).map f = f.quotientMap p := rfl

instance (p : ℤ) : ((quotientFunctor p : DecreasingFilteredObject C ⥤ C)).PreservesZeroMorphisms where
  map_zero X Y := Hom.quotientMap_zero X Y p

end Quotients

/-! ## The associated graded functor -/

section Graded

variable [HasZeroMorphisms C] [HasCokernels C]

namespace Hom

variable {X Y Z : DecreasingFilteredObject C}

/-- The morphism induced by a filtered morphism on the `p`-th graded pieces. -/
noncomputable def gradedPieceMap (f : X ⟶ Y) (p : ℤ) : X.gradedPiece p ⟶ Y.gradedPiece p :=
  cokernel.map (X.filtration.succInclusion p) (Y.filtration.succInclusion p)
    (f.stageMap (p + 1)) (f.stageMap p)
    (succInclusion_naturality f p)

/-- The morphism induced on associated graded objects by a filtered morphism. -/
noncomputable def associatedGradedMap (f : X ⟶ Y) : X.associatedGraded ⟶ Y.associatedGraded :=
  fun p ↦ f.gradedPieceMap p

/-- The induced map on graded pieces preserves identities. -/
theorem gradedPieceMap_id (X : DecreasingFilteredObject C) (p : ℤ) :
    (𝟙 X : X ⟶ X).gradedPieceMap p = 𝟙 (X.gradedPiece p) := by
  apply (cancel_epi (cokernel.π (X.filtration.succInclusion p))).1
  have h : (𝟙 X : X ⟶ X).stageMap p = 𝟙 (X.stage p) := Hom.stageMap_id X p
  simp [gradedPieceMap, h]

/-- The induced map on graded pieces preserves composition. -/
theorem gradedPieceMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℤ) :
    (f ≫ g).gradedPieceMap p = f.gradedPieceMap p ≫ g.gradedPieceMap p := by
  apply (cancel_epi (cokernel.π (X.filtration.succInclusion p))).1
  have h : (f ≫ g).stageMap p = f.stageMap p ≫ g.stageMap p := Hom.stageMap_comp f g p
  simp [gradedPieceMap, h, Category.assoc]

/-- The induced map on graded pieces preserves zero morphisms. -/
theorem gradedPieceMap_zero (X Y : DecreasingFilteredObject C) (p : ℤ) :
    (0 : X ⟶ Y).gradedPieceMap p = 0 := by
  apply (cancel_epi (cokernel.π (X.filtration.succInclusion p))).1
  simp [gradedPieceMap, Hom.stageMap_zero]

/-- A zero composite of filtered morphisms induces a zero composite on every graded piece. -/
theorem gradedPieceMap_comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) (hcomp : f ≫ g = 0) (p : ℤ) :
    f.gradedPieceMap p ≫ g.gradedPieceMap p = 0 := by
  rw [← gradedPieceMap_comp, hcomp, gradedPieceMap_zero]

/-- The induced map on associated graded objects preserves identities. -/
theorem associatedGradedMap_id (X : DecreasingFilteredObject C) :
    (𝟙 X : X ⟶ X).associatedGradedMap = 𝟙 X.associatedGraded := by
  funext p
  exact gradedPieceMap_id X p

/-- The induced map on associated graded objects preserves composition. -/
theorem associatedGradedMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).associatedGradedMap = f.associatedGradedMap ≫ g.associatedGradedMap := by
  funext p
  exact gradedPieceMap_comp f g p

/-- Evaluating the associated-graded map of a composite gives the composite of the evaluated
graded-piece maps. -/
theorem associatedGradedMap_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℤ) :
    ((f ≫ g).associatedGradedMap) p = f.associatedGradedMap p ≫ g.associatedGradedMap p :=
  gradedPieceMap_comp f g p

/-- The induced map on associated graded objects preserves zero morphisms. -/
theorem associatedGradedMap_zero (X Y : DecreasingFilteredObject C) :
    (0 : X ⟶ Y).associatedGradedMap = 0 := by
  funext p
  exact gradedPieceMap_zero X Y p

end Hom

/-- The associated graded functor on filtered objects. -/
@[stacks 0121 "associated graded functor"]
noncomputable def associatedGradedFunctor : DecreasingFilteredObject C ⥤ GradedObject ℤ C where
  obj A := A.associatedGraded
  map f := f.associatedGradedMap
  map_id A := Hom.associatedGradedMap_id A
  map_comp f g := Hom.associatedGradedMap_comp f g

/-- Evaluation of the associated graded functor on objects. -/
@[simp]
theorem associatedGradedFunctor_obj (A : DecreasingFilteredObject C) :
    associatedGradedFunctor.obj A = A.associatedGraded := rfl

/-- Evaluation of the associated graded functor on morphisms. -/
@[simp]
theorem associatedGradedFunctor_map {A B : DecreasingFilteredObject C} (f : A ⟶ B) :
    associatedGradedFunctor.map f = f.associatedGradedMap := rfl

instance :
    ((associatedGradedFunctor : DecreasingFilteredObject C ⥤ GradedObject ℤ C)).PreservesZeroMorphisms where
  map_zero X Y := Hom.associatedGradedMap_zero X Y



end Graded

end

variable [HasZeroMorphisms C] [HasCokernels C]

/-- A filtered object is filtered-projective when every graded piece is projective. -/
class IsFilteredProjective (I : DecreasingFilteredObject C) : Prop where
  projective (p : ℤ) : Projective (I.gradedPiece p)

attribute [instance] IsFilteredProjective.projective

/-- The filtered object with zero ambient object and maximal stages. -/
noncomputable abbrev zeroObject [HasZeroObject C] : DecreasingFilteredObject C where
  obj := (0 : C)
  filtration := { toFun := fun _ ↦ ⊤, monotone' := fun _ _ _ ↦ le_rfl }

@[reducible] noncomputable def hasZeroObject [HasZeroObject C] :
    HasZeroObject (DecreasingFilteredObject C) :=
  ⟨⟨zeroObject, by
    rw [IsZero.iff_id_eq_zero]
    apply Hom.ext
    exact (isZero_zero C).eq_of_src _ _⟩⟩

noncomputable instance instHasZeroObject [HasZeroObject C] :
    HasZeroObject (DecreasingFilteredObject C) := hasZeroObject

/-- A filtered object is filtered-injective when each associated graded piece is injective. -/
class IsFilteredInjective (I : DecreasingFilteredObject C) : Prop where
  injective (p : ℤ) : Injective (I.gradedPiece p)

attribute [instance] IsFilteredInjective.injective

end DecreasingFilteredObject

end CategoryTheory
