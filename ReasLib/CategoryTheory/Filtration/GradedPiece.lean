module

public import ReasLib.CategoryTheory.Filtration.Object

/-! Graded-piece object data are owned by `Object`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.DecreasingFiltration

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C] {A : C}

/-- The graded piece at index `p` is the cokernel of `F.succInclusion p`. -/
@[stacks 0121 "graded pieces of decreasing filtrations"]
noncomputable abbrev gradedPiece (F : DecreasingFiltration A) (p : ℤ) : C :=
  cokernel (F.succInclusion p)

end CategoryTheory.DecreasingFiltration
