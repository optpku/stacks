module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure.Reduced
import StacksCheckRecall

universe u

/- Lemma 29.7.8: for an open subscheme `U ⊆ X` of a reduced scheme `X`, topological density,
invertibility of the canonical closure immersion, and scheme-theoretic density are equivalent. -/
@[stacks 056D] #check
  (AlgebraicGeometry.SchemeTheoreticClosure.density_tfae_of_isReduced :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsReduced X] (U : X.Opens),
      List.TFAE [Dense (U : Set X),
        CategoryTheory.IsIso (AlgebraicGeometry.schemeTheoreticClosureι U),
        AlgebraicGeometry.schemeTheoreticallyDense U])
