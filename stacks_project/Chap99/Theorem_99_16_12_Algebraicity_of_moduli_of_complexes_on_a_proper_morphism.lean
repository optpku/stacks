module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Algebraic

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped BasedFunctor

universe u

/- Theorem 99.16.12 (Algebraicity of moduli of complexes on a proper morphism).
For a proper, flat morphism of finite presentation between algebraic spaces over
`S`, the moduli stack of complexes is algebraic over `S`. -/
@[stacks 0DLN] #check
  (AlgebraicGeometry.AlgebraicSpace.Complexes.isAlgebraicStack :
    ∀ {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
      [Proper f] [Flat f] [FinitePresentation f],
      ∃ (Y : GroupoidsOver S)
        (F : Y.toBasedCategory ⥤ᵇ
          (AlgebraicGeometry.AlgebraicSpace.Complexes.toGroupoids f).toBasedCategory),
        F.IsEquivalence ∧ AlgebraicGeometry.AlgebraicStack Y)
