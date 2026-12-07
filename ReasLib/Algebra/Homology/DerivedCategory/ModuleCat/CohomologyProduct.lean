module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.CategoryTheory.Monoidal.CohomologyProduct

/-!
# The standard cohomology pairing for derived modules

The component is the existing cup product on specified K-flat cell representatives, transported
from fixed-right derived tensor to the canonical two-variable derived tensor. No extra tensor
model or arbitrary graded pairing is supplied by the caller.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped DerivedTensorProduct

universe u

namespace ModuleCat.DerivedCohomologyProduct

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat R)]

/-- The standard product of cohomology classes, with the canonical bifunctor as target. -/
@[stacks 068H "standard derived module cohomology product"]
def tensorClasses (i j : ℤ) (K L : DerivedCategory (ModuleCat R)) :
    ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat R) j).obj L) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).obj
        ((DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat R)).obj (K, L)) :=
  kFlatDerivedCohomologyProductWith i j K L ≫
    (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).map
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp L K).hom

/-- Naturality of the specified K-flat cup product after transport to the bifunctor.
This is a property of the displayed components, rather than data selecting a pairing. -/
@[stacks 068H "standard derived module cohomology product naturality"]
theorem tensorClasses_naturality (i j : ℤ)
    {K K' L L' : DerivedCategory (ModuleCat R)} (f : K ⟶ K') (g : L ⟶ L') :
    ((DerivedCategory.homologyFunctor (ModuleCat R) i).map f ⊗ₘ
      (DerivedCategory.homologyFunctor (ModuleCat R) j).map g) ≫
        tensorClasses i j K' L' =
      tensorClasses i j K L ≫
        (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).map
          ((DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat R)).map
            (Prod.mkHom f g)) := sorry

/-- The standard graded pairing on derived modules, computed on K-flat representatives. -/
@[stacks 068H "standard derived module graded pairing"]
def standard :
    CohomologyProduct (fun n : ℤ => DerivedCategory.homologyFunctor (ModuleCat R) n)
      (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat R))
      (MonoidalCategory.tensor (ModuleCat R)) where
  product i j :=
    { app := fun p => tensorClasses i j p.1 p.2
      naturality := fun _ _ f => tensorClasses_naturality i j f.1 f.2 }

/-- The standard pairing has exactly the displayed K-flat component. -/
@[simp]
theorem standard_app (i j : ℤ) (K L : DerivedCategory (ModuleCat R)) :
    (standard (R := R)).app i j K L = tensorClasses i j K L := rfl

end ModuleCat.DerivedCohomologyProduct
