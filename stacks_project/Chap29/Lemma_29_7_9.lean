module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure.Reduced
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 29.7.9 (1): if `U ⊆ X` is a reduced open subscheme, then its canonical
scheme-theoretic closure immersion is an isomorphism exactly when `U` is
scheme-theoretically dense in `X`. -/
@[stacks 056E] #check
  (AlgebraicGeometry.schemeTheoreticClosure_eq_self_iff_schemeTheoreticallyDense_of_isReduced :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} (U : X.Opens)
      [AlgebraicGeometry.IsReduced U.toScheme],
      CategoryTheory.IsIso (AlgebraicGeometry.schemeTheoreticClosureι U) ↔
        AlgebraicGeometry.schemeTheoreticallyDense U)

/- Lemma 29.7.9 (2): if `U ⊆ X` is a reduced open subscheme whose canonical
scheme-theoretic closure immersion is an isomorphism, then `X` is reduced. -/
@[stacks 056E] #check
  (AlgebraicGeometry.isReduced_of_schemeTheoreticClosure_eq_self_of_isReduced :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} (U : X.Opens)
      [AlgebraicGeometry.IsReduced U.toScheme],
      CategoryTheory.IsIso (AlgebraicGeometry.schemeTheoreticClosureι U) →
        AlgebraicGeometry.IsReduced X)
