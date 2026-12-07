module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Equivalence

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped BasedFunctor

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Complexes

/-- Algebraicity of the moduli of complexes, both for its given large-Hom
presentation and through an equivalent presentation in the shared
`AlgebraicGeometry.AlgebraicStack` API. The equivalence is over `Over S`;
no smaller presentation or equivalence is selected as data. -/
theorem algebraicity {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
    [Proper f] [Flat f] [FinitePresentation f] :
    CohStack.AlgebraicStack (toGroupoids f) ∧
      ∃ (Y : GroupoidsOver S)
        (F : Y.toBasedCategory ⥤ᵇ (toGroupoids f).toBasedCategory),
        F.IsEquivalence ∧ AlgebraicGeometry.AlgebraicStack Y := sorry

/-- For a proper, flat morphism of finite presentation between algebraic spaces
over a scheme, the groupoid fibration of relatively perfect complexes with
vanishing negative fibre self-Ext is an algebraic stack. -/
instance instAlgebraicStack {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
    [Proper f] [Flat f] [FinitePresentation f] :
    CohStack.AlgebraicStack (toGroupoids f) :=
  (algebraicity f).1

/-- The moduli of complexes is equivalent over the big fppf site to an
algebraic stack in the shared `AlgebraicGeometry.AlgebraicStack` API. -/
theorem isAlgebraicStack {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
    [Proper f] [Flat f] [FinitePresentation f] :
    ∃ (Y : GroupoidsOver S)
      (F : Y.toBasedCategory ⥤ᵇ (toGroupoids f).toBasedCategory),
      F.IsEquivalence ∧ AlgebraicGeometry.AlgebraicStack Y :=
  (algebraicity f).2

end AlgebraicGeometry.AlgebraicSpace.Complexes
