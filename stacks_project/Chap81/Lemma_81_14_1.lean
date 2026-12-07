module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.ElementaryDistinguishedSquare
import StacksCheckRecall

/-!
# Lemma 81.14.1

Separatedness of a morphism of algebraic spaces can be read off from an
elementary distinguished square whose legs over the target are separated and
whose mixed comparison of fibre products is closed and whose self-comparison
`V ×_X V ⟶ V ×_Y V` is a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.14.1. Let `S` be a scheme. Let `g : X ⟶ Y` be a morphism of algebraic
spaces over `S`. If `(j : U ⟶ X, f : V ⟶ X)` is an elementary distinguished
square such that `U ⟶ Y` and `V ⟶ Y` are separated and
`U ×_X V ⟶ U ×_Y V` is closed and `V ×_X V ⟶ V ×_Y V` is a closed immersion,
then `X ⟶ Y` is separated. -/
-- The printed Stacks statement is false: squaring on X = A¹/(x ∼ −x for x ≠ 0) is a counterexample.
@[stacks 0F45] #check
  (AlgebraicGeometry.AlgebraicSpace.Separated.of_isElementaryDistinguishedSquare :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (g : X ⟶ Y) {U V : AlgebraicSpace S} (j : U ⟶ X) (f : V ⟶ X)
    [IsElementaryDistinguishedSquare j f] [Separated (j ≫ g)] [Separated (f ≫ g)]
    [Closed (pullback.mapDesc j f g)]
    [AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion (pullback.mapDesc f f g)],
    Separated g)
