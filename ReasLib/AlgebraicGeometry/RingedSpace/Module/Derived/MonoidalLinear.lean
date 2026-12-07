module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Scalars for the canonical derived tensor product

The scalar action is constructed from a specified map to global functions. It is not
an arbitrary `Linear` instance and is not registered globally. The tensor is the
canonical K-flat tensor, with its three existing explicit descent/localization boundaries.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uR u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

/-- The scalar structure obtained by restricting the global-function action and then
passing to the derived category. -/
@[reducible]
def scalarLinear (X : RingedSpace.{u}) {R : Type uR} [CommRing R]
    (φ : R →+* globalSectionsRing X) : Linear R (ModuleDerived X) :=
  @DerivedCategory.instLinear R _ X.Modules _ _
    (Linear.ofRingMorphism ((GlobalSections.centerHom X).comp φ)) _

/-- The canonical K-flat derived tensor is additive in each variable. -/
@[instance]
theorem canonicalMonoidalPreadditive (X : RingedSpace.{u})
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] : MonoidalPreadditive (ModuleDerived X) := sorry

/-- The canonical K-flat tensor respects the action induced by any map to global
functions. This is compatibility of tensoring on all morphisms, independently of
perfectness or any closed structure. -/
theorem monoidalLinearFor (X : RingedSpace.{u})
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] {R : Type uR} [CommRing R]
    (φ : R →+* globalSectionsRing X) :
    letI := scalarLinear X φ
    MonoidalLinear R (ModuleDerived X) := sorry

end AlgebraicGeometry.RingedSpace.ModuleDerived
