module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
import StacksCheckRecall

/-!
# Equation 15.64.0.2 (068I)

Repository source label: 15.63.0.2.

@stack 068I
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (K L : derived R)

/- Equation 15.64.0.2 (068I): the derived tensor product of the scalar extensions of `K` and `L`
is canonically isomorphic to the scalar extension of their derived tensor product.  This is the
source-facing orientation of the canonical two-variable scalar-extension comparison. -/
@[stacks 068I]
#check
  (((nativeComparisonIso (algebraMap R A)).app (K, L)).symm :
    ((extension (algebraMap R A)).prod (extension (algebraMap R A)) ⋙ derivedTensor A).obj
          (K, L) ≅
      (derivedTensor R ⋙ extension (algebraMap R A)).obj (K, L))

#print axioms nativeComparisonIso

end CategoryTheory.ModuleCat.DerivedExtension.Tensor

-- The carrier-polymorphic owner retains independent ring and carrier universes.
#check @CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent.Derived.comparisonIso

section
open CategoryTheory.ModuleCat.DerivedExtension.Tensor
variable {R S : Type u} [CommRing R] [CommRing S] [Small.{u} R]
variable (σ : R →+* S)
variable (w :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
variable (K L : derived R)
-- 068I uses the inverse of exactly this witness's comparison.
#check ((Independent.Derived.alignedComparisonIso σ w).app (K, L)).symm
end

section IndependentUniverses
universe r s v wR wS
open CategoryTheory.ModuleCat.DerivedExtension.Tensor
variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable [HasDerivedCategory.{wR} (ModuleCat.{v} R)]
variable [HasDerivedCategory.{wS} (ModuleCat.{max s v} S)]
variable [_root_.ModuleCat.UniverseTensor.Has.{wR, v} R]
variable [_root_.ModuleCat.UniverseTensor.Has.{wS, max s v} S] [Small.{v} R]
variable (σ : R →+* S)
variable (w :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{r, s, v} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
variable (K L : DerivedCategory (ModuleCat.{v} R))
#check (((Independent.Derived.comparisonIso σ w).app (K, L)).symm :
  ((Independent.Derived.E σ w).prod (Independent.Derived.E σ w) ⋙
    _root_.ModuleCat.UniverseTensor.derived S).obj (K, L) ≅
  (_root_.ModuleCat.UniverseTensor.derived R ⋙ Independent.Derived.E σ w).obj (K, L))
end IndependentUniverses
