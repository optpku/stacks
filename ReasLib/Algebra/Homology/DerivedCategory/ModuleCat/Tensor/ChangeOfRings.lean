module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor product under change of rings

For a ring map `R ⟶ A` and a fixed object of `D(A)`, this leaf packages derived scalar
extension followed by the fixed-right derived tensor product.  The resulting functor is the
canonical owner of the change-of-rings notation `K ⊗[R]^L[A] N`.
For an actual complex `N`, `derivedTensorChangeOfRingsCounit` and
`derivedTensorChangeOfRings_isLeftDerivedFunctor` identify this composite with the left
derived functor of total tensoring over `R` with `N`.

@stack 06Y6
@stack 0BYK
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory

variable {R A : Type u} [CommRing R] [CommRing A]

local notation "DModA" => DerivedCategory (ModuleCat A)

/-- Lemma 15.60.1 (1): for a ring map `σ : R ⟶ A` and `N : D(A)`, derived tensoring over
`R` with target `N` is derived scalar extension followed by derived tensoring over `A`. -/
@[stacks 06Y6 "(1) derived change-of-rings functor"]
noncomputable def derivedTensorChangeOfRings (σ : R →+* A) (N : DModA) :
    DerivedCategory (ModuleCat R) ⥤ DModA :=
  ModuleCat.derivedExtensionOfScalars σ ⋙ DerivedCategory.derivedTensorProduct N

/-- The ordinary total-tensor functor `K(R) ⥤ D(A)` for a fixed complex `N`.
We use the canonical scalar-extension presentation
`Tot((A ⊗[R] P) ⊗[A] N)` of `Tot(P ⊗[R] N)`, retaining the `A`-action.
Neither factor is replaced by a resolution here. -/
noncomputable def derivedTensorChangeOfRingsSource
    (σ : R →+* A) (N : CochainComplex (ModuleCat A) ℤ) :
    HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ⥤ DModA :=
  (ModuleCat.extendScalars σ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.DerivedTensor.Bifunctor.Right.source N

/-- On complexes the source is ordinary total tensor, with scalar extension in each degree.
This is the standard `A`-module presentation of `Tot(P ⊗[R] N)`. -/
noncomputable def derivedTensorChangeOfRingsSourceObjIso
    (σ : R →+* A) (N : CochainComplex (ModuleCat A) ℤ)
    (P : CochainComplex (ModuleCat R) ℤ) :
    (derivedTensorChangeOfRingsSource σ N).obj
        ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj P) ≅
      DerivedCategory.Q.obj
        (MonoidalCategory.tensorObj
          (((ModuleCat.extendScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          N) :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.source N).mapIso
      (((ModuleCat.extendScalars σ).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app P) ≪≫
    DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso _ N

/-- The canonical comparison from the derived change-of-rings composite to ordinary total
tensor with the given complex `N`.  It composes the scalar-extension counit with the
two-variable tensor counit, using only the canonical comparison `Qh(quotient N) ≅ Q N`.
In particular it does not require `N` to be K-flat. -/
noncomputable def derivedTensorChangeOfRingsCounit
    (σ : R →+* A) (N : CochainComplex (ModuleCat A) ℤ) :
    (DerivedCategory.Qh :
        HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ⥤
          DerivedCategory (ModuleCat R)) ⋙
        derivedTensorChangeOfRings σ (DerivedCategory.Q.obj N) ⟶
      derivedTensorChangeOfRingsSource σ N :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (ModuleCat.derivedExtensionOfScalarsCounit σ)
      (DerivedCategory.derivedTensorProduct (DerivedCategory.Q.obj N)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft
      ((ModuleCat.extendScalars σ).mapHomotopyCategory (ComplexShape.up ℤ))
      (Functor.whiskerLeft DerivedCategory.Qh
          (DerivedCategory.DerivedTensorProduct.bifunctorIso
            (DerivedCategory.Q.obj N)).hom ≫
        Functor.whiskerLeft DerivedCategory.Qh
          ((Functor.curry.obj
            (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat A))).flip.mapIso
              ((DerivedCategory.quotientCompQhIso (ModuleCat A)).app N)).inv ≫
        DerivedCategory.DerivedTensor.Bifunctor.Right.counit N)

/-- Stacks 06Y6: the composite defining change of rings is the left derived functor of
ordinary total tensor with `N`, localized at all quasi-isomorphisms in `K(R)`.
There is no boundedness or flatness hypothesis on `N`. -/
@[stacks 06Y6 "left-derived universal property of total tensor under change of rings"]
theorem derivedTensorChangeOfRings_isLeftDerivedFunctor
    (σ : R →+* A) (N : CochainComplex (ModuleCat A) ℤ) :
    (derivedTensorChangeOfRings σ (DerivedCategory.Q.obj N)).IsLeftDerivedFunctor
      (derivedTensorChangeOfRingsCounit σ N)
      (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)) := sorry

namespace DerivedTensorChangeOfRings

/- The source-facing notation for the derived change-of-rings object. -/
set_option quotPrecheck false in
scoped notation:70 K:70 " ⊗[" R:70 "]^L[" A:70 "] " N:71 =>
  (CategoryTheory.derivedTensorChangeOfRings (algebraMap R A) N).obj K

end DerivedTensorChangeOfRings

/-- The canonical change-of-rings functor commutes with integer shifts. -/
@[stacks 06Y6 "shift compatibility of derived tensor change of rings"]
noncomputable instance derivedTensorChangeOfRings_commShift (σ : R →+* A) (N : DModA) :
    (derivedTensorChangeOfRings σ N).CommShift ℤ :=
  Functor.CommShift.comp (ModuleCat.derivedExtensionOfScalars σ)
    (DerivedCategory.derivedTensorProduct N)

/-- Lemma 15.60.1 (2): derived tensor product under change of rings is an exact functor of
triangulated derived categories. -/
@[stacks 06Y6 "(2) triangulated exactness"]
theorem derivedTensorChangeOfRings_isTriangulated (σ : R →+* A) (N : DModA) :
    (derivedTensorChangeOfRings σ N).IsTriangulated := by
  letI := derivedTensorProduct_isTriangulated N
  change (ModuleCat.derivedExtensionOfScalars σ ⋙
    DerivedCategory.derivedTensorProduct N).IsTriangulated
  infer_instance

/-- Lemma 15.60.1 (3): objectwise, change-of-rings derived tensor product is scalar extension
followed by the derived tensor product over the target ring. -/
@[stacks 06Y6 "(3) scalar-extension factorization"]
noncomputable def derivedTensorChangeOfRingsObjIso
    (σ : R →+* A) (N : DModA) (K : DerivedCategory (ModuleCat R)) :
    (derivedTensorChangeOfRings σ N).obj K ≅
      (DerivedCategory.derivedTensorProduct N).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj K) :=
  Iso.refl _

/-- A morphism in the fixed right argument induces a natural transformation between the
corresponding change-of-rings functors. -/
@[stacks 0BYK "derived tensor change-of-rings transformation"]
noncomputable def derivedTensorChangeOfRingsMap
    (σ : R →+* A) {L N : DModA} (f : L ⟶ N) :
    derivedTensorChangeOfRings σ L ⟶ derivedTensorChangeOfRings σ N :=
  Functor.whiskerLeft (ModuleCat.derivedExtensionOfScalars σ)
    ((DerivedCategory.DerivedTensorProduct.bifunctorIso L).hom ≫
      (Functor.curry.obj
        (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat A))).flip.map f ≫
      (DerivedCategory.DerivedTensorProduct.bifunctorIso N).inv)

/-- The component of `derivedTensorChangeOfRingsMap` is the canonical two-variable derived
tensor map on `(𝟙,f)`, transported through the fixed-right comparisons. -/
theorem derivedTensorChangeOfRingsMap_app
    (σ : R →+* A) {L N : DModA} (f : L ⟶ N) (K : DerivedCategory (ModuleCat R)) :
    (derivedTensorChangeOfRingsMap σ f).app K =
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
          ((ModuleCat.derivedExtensionOfScalars σ).obj K) L).hom ≫
        (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat A)).map
          (Prod.mkHom (𝟙 _) f) ≫
        (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
          ((ModuleCat.derivedExtensionOfScalars σ).obj K) N).inv := sorry

/-- Lemma 15.60.2 (1): a map of complexes of `A`-modules induces a natural transformation
between the corresponding change-of-rings derived tensor functors. -/
@[stacks 0BYK "(1) induced derived tensor transformation"]
noncomputable def derivedTensorChangeOfRingsMapOfComplex
    (σ : R →+* A) {L N : CochainComplex (ModuleCat A) ℤ} (f : L ⟶ N) :
    derivedTensorChangeOfRings σ (DerivedCategory.Q.obj L) ⟶
      derivedTensorChangeOfRings σ (DerivedCategory.Q.obj N) :=
  derivedTensorChangeOfRingsMap σ (DerivedCategory.Q.map f)

/-- An isomorphism in the fixed right argument induces an isomorphism of change-of-rings
functors. -/
theorem derivedTensorChangeOfRingsMap_isIso
    (σ : R →+* A) {L N : DModA} (f : L ⟶ N) [IsIso f] :
    IsIso (derivedTensorChangeOfRingsMap σ f) := sorry

/-- Lemma 15.60.2 (2): a quasi-isomorphism of complexes induces an isomorphism of
change-of-rings derived tensor functors. -/
@[stacks 0BYK "(2) quasi-isomorphism induces a functor isomorphism"]
theorem derivedTensorChangeOfRingsMapOfComplex_isIso
    (σ : R →+* A) {L N : CochainComplex (ModuleCat A) ℤ} (f : L ⟶ N) [QuasiIso f] :
    IsIso (derivedTensorChangeOfRingsMapOfComplex σ f) := sorry

end CategoryTheory
