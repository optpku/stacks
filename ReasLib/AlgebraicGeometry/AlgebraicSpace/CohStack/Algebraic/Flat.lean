module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- For a finitely presented, separated, flat morphism of algebraic spaces over
a scheme, the groupoid fibration of finitely presented quasi-coherent modules
on its scheme-valued fibres, flat over the test scheme with proper support,
is an algebraic stack. -/
instance instAlgebraicStackOfFlat {S : Scheme.{u}} {X B : AlgebraicSpace S}
    (f : X ⟶ B) [FinitePresentation f] [Separated f] [Flat f] :
    AlgebraicStack (toGroupoids f) := sorry

end AlgebraicGeometry.AlgebraicSpace.CohStack
