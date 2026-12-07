module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ModuleTensor
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf
open CategoryTheory.DerivedCategory
open Opposite
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u v

/- Lemma 59.96.5 - derived global sections commute with tensoring by a constant complex. -/
@[stacks 0F12] #check AlgebraicGeometry.Scheme.Etale.rGamma_tensor_constant_module

end
