module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Standard.Localization

@[expose] public section

universe u v

/- Lemma 16.3.7 (1): standard smoothness after inverting `a` gives smoothness and free Kähler
differentials. -/
@[stacks 07EZ] #check fun {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (a : A) [Algebra.IsStandardSmooth R (Localization.Away a)] ↦
  And.intro
    (inferInstance : Algebra.Smooth R (Localization.Away a))
    (inferInstance : Module.Free (Localization.Away a) Ω[Localization.Away a⁄R])

/- Lemma 16.3.7 (2): smoothness together with free Kähler differentials implies smoothness
together with stably free Kähler differentials. -/
@[stacks 07EZ] #check fun {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (a : A)
    (h : Algebra.Smooth R (Localization.Away a) ∧
      Module.Free (Localization.Away a) Ω[Localization.Away a⁄R]) ↦
  And.intro h.1 (Module.StablyFree.of_free h.2)

/- Lemma 16.3.7 (3): smoothness together with stably free Kähler differentials implies
smoothness. -/
@[stacks 07EZ] #check fun {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (a : A)
    (h : Algebra.Smooth R (Localization.Away a) ∧
      Module.StablyFree (Localization.Away a) Ω[Localization.Away a⁄R]) ↦
  h.1

/- Lemma 16.3.7 (4): every elementary standard element is strictly standard. -/
@[stacks 07EZ] #check @Algebra.IsElementaryStandard.isStrictlyStandard

/- Lemma 16.3.7 (5): an elementary standard element gives a standard-smooth localization. -/
@[stacks 07EZ] #check @Algebra.IsElementaryStandard.isStandardSmoothAway

/- Lemma 16.3.7 (6): a strictly standard element gives a smooth localization with stably free
Kähler differentials. -/
@[stacks 07EZ] #check fun {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} (h : Algebra.IsStrictlyStandard R a) ↦
  And.intro (Algebra.IsStrictlyStandard.smoothAway h)
    (Algebra.IsStrictlyStandard.stablyFree_kaehlerDifferential_away h)

/- Lemma 16.3.7 (7): smoothness and stable freeness after inverting `a` eventually make every
sufficiently large power of `a` strictly standard. -/
@[stacks 07EZ] #check fun {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] (a : A)
    (h : Algebra.Smooth R (Localization.Away a) ∧
      Module.StablyFree (Localization.Away a) Ω[Localization.Away a⁄R]) ↦
  Filter.eventually_atTop.1
    (@Algebra.IsStrictlyStandard.eventually_pow R A _ _ _ _ a h.1 h.2)

/-!
Erratum to Lemma 16.3.7(f): the implication from standard smoothness of `A_a`
to eventual elementary standard powers is false. A counterexample is the nodal
cubic over `ℚ`,
`A = ℚ[x, y] / (y^2 - x^3 - x^2)`, with `a = x`. Under
`x = X^2 - 1` and `y = X^3 - X`, this is the subring of `ℚ[X]` consisting of
polynomials with equal values at `1` and `-1`; consequently
`A_a ≃ ℚ[X]_{X^2 - 1}` is standard smooth over `ℚ`. Nevertheless no power
`a^e` is elementary standard: such a presentation would force a polynomial
`v` in that subring whose derivative is a unit of the localization, hence a
nonzero scalar times `(X - 1)^i (X + 1)^j`, contradicting Rolle's theorem and
`v(1) = v(-1)`. Thus the false clause is intentionally omitted here and from
the library API; clauses (a)--(e) above remain checked.
-/
