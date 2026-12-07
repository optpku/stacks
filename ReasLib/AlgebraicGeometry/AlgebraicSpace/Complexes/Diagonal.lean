module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.StructureMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.FinitePresentation

/-! # Representability, quasi-affineness and finite presentation of the complexes-stack diagonal -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.CohStack.Hom renaming FinitePresentation → RepresentablyOfFinitePresentation, diagonal → relativeDiagonal
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Complexes

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- For a proper, flat morphism of finite presentation, the relative diagonal
over the base of the stack of admissible relatively perfect complexes is of finite presentation. -/
instance instFinitePresentation_diagonal (f : X ⟶ B)
    [Proper f] [Flat f] [AlgebraicSpace.FinitePresentation f] :
    RepresentablyOfFinitePresentation (relativeDiagonal (toBase f)) := sorry

/-- The relative diagonal is representable by algebraic spaces, and every
representing morphism is quasi-affine. More precisely, for two admissible
complexes `E, E′` over `T`, Isom factors through the open
`W(E,E′) ∩ W(E′,E)` of Stacks 0DLC and is affine and of finite presentation
over that open. The open need not be all of `T`. -/
theorem diagonal_representable_quasiAffine (f : X ⟶ B)
    [Proper f] [Flat f] [AlgebraicSpace.FinitePresentation f] :
    AlgebraicGeometry.GroupScheme.Classifying.relativelyRepresentableByAlgebraicSpaces
        (relativeDiagonal (toBase f)) ∧
      ∀ ⦃U : Over S⦄
        (y : AlgebraicGeometry.GroupScheme.Classifying.slice U ⟶
          CategoryTheory.TwoFibreProduct.apex (toBase f) (toBase f))
        (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
        AlgebraicGeometry.GroupScheme.Classifying.RepresentsBaseChange
          (relativeDiagonal (toBase f)) y Fy fy → AlgebraicSpace.QuasiAffine fy := by
  constructor
  · exact RepresentablyOfFinitePresentation.representable
      (f := relativeDiagonal (toBase f))
  · sorry

end AlgebraicGeometry.AlgebraicSpace.Complexes
