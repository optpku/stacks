module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right scalar-extension tensor comparison

@stack 064M

The scalar-extension tensor comparison is naturally a two-variable statement.  This leaf owns
the fixed-right specialization needed by change-of-rings towers, while retaining the canonical
two-variable comparison as the data owner.  The ring parameters are aligned here with the current
`ModuleCat` facade; the underlying scalar-extension and derived-tensor APIs remain universe-aware.
The specialization is a 064M projection formula; the three-ring 08YU composition is a separate
consumer and should not be conflated with this single-ring component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.FixedRight

variable {R S : Type u} [CommRing R] [CommRing S]

local notation "DR" => DerivedCategory (ModuleCat R)

/-- The component of the fixed-right scalar-extension comparison at `X` and `N`. -/
@[stacks 064M "fixed-right scalar-extension tensor comparison component"]
noncomputable def comparisonIsoApp
    (σ : R →+* S) (N : DR) (X : DR) :
    (DerivedCategory.derivedTensorProduct N ⋙
        ModuleCat.derivedExtensionOfScalars σ).obj X ≅
      (ModuleCat.derivedExtensionOfScalars σ ⋙
        DerivedCategory.derivedTensorProduct
          ((ModuleCat.derivedExtensionOfScalars σ).obj N)).obj X :=
  (ModuleCat.derivedExtensionOfScalars σ).mapIso
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor X N) ≪≫
    (ModuleCat.DerivedExtension.Tensor.comparisonIso σ).app (X, N) ≪≫
    (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      ((ModuleCat.derivedExtensionOfScalars σ).obj X)
      ((ModuleCat.derivedExtensionOfScalars σ).obj N)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed-right comparison obtained directly from the native independent comparison. -/
noncomputable def nativeComparisonIso (σ : R →+* S) (N : DR) :
    DerivedCategory.derivedTensorProduct N ⋙ ModuleCat.derivedExtensionOfScalars σ ≅
      ModuleCat.derivedExtensionOfScalars σ ⋙ DerivedCategory.derivedTensorProduct
        ((ModuleCat.derivedExtensionOfScalars σ).obj N) := by
  let E : DR ⥤ DerivedCategory (ModuleCat.{u} S) := ModuleCat.derivedExtensionOfScalars σ
  let e : DerivedCategory.DerivedTensor.Bifunctor.rightFunctor N ⋙ E ≅
      E ⋙ DerivedCategory.DerivedTensor.Bifunctor.rightFunctor (E.obj N) :=
    NatIso.ofComponents
      (fun X => (ModuleCat.DerivedExtension.Tensor.nativeComparisonIso σ).app (X, N))
      (by
        intro X Y f
        change E.map ((ModuleCat.DerivedExtension.Tensor.derivedTensor R).map
            (Prod.mkHom f (𝟙 N))) ≫ _ =
          _ ≫ (ModuleCat.DerivedExtension.Tensor.derivedTensor S).map
            (Prod.mkHom (E.map f) (𝟙 _))
        have hn :=
          (ModuleCat.DerivedExtension.Tensor.nativeComparisonIso σ).hom.naturality
            (Prod.mkHom f (𝟙 N))
        simp only [Functor.comp_map, Functor.prod_map, Functor.map_id] at hn
        exact hn)
  exact Functor.isoWhiskerRight (DerivedCategory.DerivedTensorProduct.bifunctorIso N) E ≪≫
    e ≪≫ Functor.isoWhiskerLeft E
      (DerivedCategory.DerivedTensorProduct.bifunctorIso (E.obj N)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Keep the legacy component's definitional form while identifying it with the native
fixed-right comparison. Existing callers may unfold the legacy component. -/
theorem comparisonIsoApp_eq_native (σ : R →+* S) (N X : DR) :
    comparisonIsoApp σ N X = (nativeComparisonIso σ N).app X := by
  simp only [nativeComparisonIso, ModuleCat.DerivedExtension.Tensor.nativeComparisonIso_eq]
  rfl

/-- Naturality of the fixed-right scalar-extension tensor comparison. -/
@[reassoc, stacks 064M "naturality of fixed-right scalar-extension comparison"]
theorem comparisonIsoApp_naturality
    (σ : R →+* S) (N : DR) {X Y : DR} (f : X ⟶ Y) :
    let F := DerivedCategory.derivedTensorProduct N ⋙
      ModuleCat.derivedExtensionOfScalars σ
    let G := ModuleCat.derivedExtensionOfScalars σ ⋙
      DerivedCategory.derivedTensorProduct ((ModuleCat.derivedExtensionOfScalars σ).obj N)
    let eX : F.obj X ≅ G.obj X := comparisonIsoApp σ N X
    let eY : F.obj Y ≅ G.obj Y := comparisonIsoApp σ N Y
    F.map f ≫ eY.hom = eX.hom ≫ G.map f := by
  dsimp only
  simp only [comparisonIsoApp_eq_native]
  exact (nativeComparisonIso σ N).hom.naturality f

/-- The fixed-right scalar-extension tensor comparison as a natural isomorphism of functors. -/
@[stacks 064M "fixed-right scalar-extension tensor comparison"]
noncomputable def comparisonIso
    (σ : R →+* S) (N : DR) :
    DerivedCategory.derivedTensorProduct N ⋙
        ModuleCat.derivedExtensionOfScalars σ ≅
      ModuleCat.derivedExtensionOfScalars σ ⋙
        DerivedCategory.derivedTensorProduct
          ((ModuleCat.derivedExtensionOfScalars σ).obj N) :=
  NatIso.ofComponents (comparisonIsoApp σ N)
    (comparisonIsoApp_naturality σ N)

/-- The named natural-isomorphism component is the fixed-right component defined above. -/
@[simp, stacks 064M "fixed-right scalar-extension comparison component formula"]
theorem comparisonIso_app
    (σ : R →+* S) (N : DR) (X : DR) :
    (comparisonIso σ N).app X = comparisonIsoApp σ N X := rfl

section Witness

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (σ : R →+* S)
variable (w :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
variable [Small.{u} R]

/-- Fixed-right specialization of the same witness's aligned comparison. -/
noncomputable def comparisonIsoAppOfWitness (N X : DR) :=
  (Independent.Derived.E σ w).mapIso
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor X N) ≪≫
    (Independent.Derived.alignedComparisonIso σ w).app (X, N) ≪≫
    (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      ((Independent.Derived.E σ w).obj X)
      ((Independent.Derived.E σ w).obj N)).symm

/-- Inverse component, exposing the aligned comparison for exactly this witness. -/
theorem comparisonIsoAppOfWitness_inv (N X : DR) :
    (comparisonIsoAppOfWitness σ w N X).inv =
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        ((Independent.Derived.E σ w).obj X)
        ((Independent.Derived.E σ w).obj N)).hom ≫
      (Independent.Derived.alignedComparisonIso σ w).inv.app (X, N) ≫
      (Independent.Derived.E σ w).map
        (DerivedCategory.DerivedTensorProduct.objIsoBifunctor X N).inv := by
  simp [comparisonIsoAppOfWitness] <;> rfl

/-- Agreement with the old entry; this is a compatibility statement, not an inverse certificate. -/
theorem comparisonIsoAppOfWitness_eq_legacy (N X : DR) :
    comparisonIsoAppOfWitness σ w N X = comparisonIsoApp σ N X := by
  unfold comparisonIsoAppOfWitness comparisonIsoApp
  rw [Independent.Derived.alignedComparisonIso_eq_legacy] <;> rfl

/-- The witness-aware fixed-right natural isomorphism. -/
noncomputable def comparisonIsoOfWitness (N : DR) :
    DerivedCategory.derivedTensorProduct N ⋙ Independent.Derived.E σ w ≅
      Independent.Derived.E σ w ⋙ DerivedCategory.derivedTensorProduct
        ((Independent.Derived.E σ w).obj N) :=
  NatIso.ofComponents (comparisonIsoAppOfWitness σ w N) (by
    intro X Y f
    rw [comparisonIsoAppOfWitness_eq_legacy, comparisonIsoAppOfWitness_eq_legacy]
    exact comparisonIsoApp_naturality σ N f)

@[simp] theorem comparisonIsoOfWitness_app (N X : DR) :
    (comparisonIsoOfWitness σ w N).app X = comparisonIsoAppOfWitness σ w N X := rfl

end Witness

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.FixedRight
