module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.FilteredColimit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicStack
open GroupoidsOver

universe u

/- Lemma 103.18.1: let `X` be a Noetherian algebraic stack.
Every quasi-coherent `𝒪_X`-module is the filtered colimit of its coherent submodules.
The subobjects are internal to `QCoh X`; the displayed colimit cocone is their image in
big-fppf module sheaves, whose components need not be ambient monomorphisms. -/
@[stacks 0GRF] #check
  (AlgebraicGeometry.AlgebraicStack.coherentSubobjects_isFilteredColimit_inModules :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] [IsNoetherian X]
      (F : QCoh X),
      CategoryTheory.IsFiltered (coherentSubobjects F) ∧
        Nonempty (CategoryTheory.Limits.IsColimit (coherentSubobjectsCoconeInModules F)))
