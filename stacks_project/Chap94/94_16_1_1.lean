module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Quotient
import StacksCheckRecall

/-!
# Canonical action of `f_can` on morphisms

The switched-comparison equation describes the fibrewise arrow rule used in
the construction of `f_can : [U/R] ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/- 94.16.1.1: the image under `fCan` of a quotient arrow represented by
`(b, a, α)` is `α.inv`. The owner states the formula for all prestack arrows,
with the stackification comparison and reindexing identifications explicit. -/
@[stacks 04TG] #check @AlgebraicGeometry.canonicalHom_eq_inv

end AlgebraicGeometry
