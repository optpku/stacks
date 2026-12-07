module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Monomorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

/- Lemma 67.10.5: the base change of a monomorphism is a monomorphism. -/
@[stacks 042P] #check
  (inferInstance :
    ∀ {S : Scheme.{u}},
      (monomorphisms (AlgebraicSpace S)).IsStableUnderBaseChange)
