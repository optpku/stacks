module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Extension
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe u

/- Lemma 37.48.3: a surjective integral morphism over an open subscheme with quasi-compact inclusion extends to a
surjective integral morphism over the ambient scheme whose pullback is isomorphic to the
original morphism over the open subscheme. -/
-- The printed statement is false: the square-zero extension over a non-retrocompact open in Spec (∏ ℤ) is a counterexample.
@[stacks 0CNX]
#check (AlgebraicGeometry.IsIntegralHom.exists_surjective_extension :
  ∀ {S V : Scheme.{u}} (U : S.Opens) [QuasiCompact U.ι] (p : V ⟶ U)
    [Surjective p] [IsIntegralHom p],
    ∃ (Vbar : Scheme.{u}) (q : Vbar ⟶ S),
      IsIntegralHom q ∧ Surjective q ∧
        Nonempty (Over.mk (pullback.snd q U.ι) ≅ Over.mk p))
