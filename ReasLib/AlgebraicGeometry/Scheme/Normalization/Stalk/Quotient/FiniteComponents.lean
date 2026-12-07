module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Quotient
public import ReasLib.RingTheory.Normalization.Basic

@[expose] public section

/-!
# Quotient comparisons for normalization stalks

The base-compatible normalization stalk comparison is used only inside
propositions. The quotient is by the image of the original source stalk, so
these comparisons apply to nonreduced schemes as well. In particular, the
target is the integral closure in the total quotient ring of the reduction,
not the normalization in the total quotient ring of the unreduced stalk.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Stalk

variable (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X] (x : X)

/-- The quotient comparison is linear over the original source stalk. The
existence theorem is eliminated only into `Prop`, without selecting data. -/
theorem pushforwardQuotient_nonempty_linearEquiv_reducedIntegralClosureQuotient :
    Nonempty (pushforwardQuotient X x ≃ₗ[X.presheaf.stalk x]
      reducedIntegralClosureQuotient X x) := by
  obtain ⟨e⟩ := pushforward_nonempty_algEquiv_reducedIntegralClosure X x
  exact ⟨pushforwardQuotientEquivOfAlgEquiv X x e⟩

/-- The extended lengths of the two quotient models agree. Either side may
be infinite; neither reducedness nor a curve or Nagata hypothesis is needed. -/
theorem pushforwardQuotientLength_eq_reducedIntegralClosureQuotientLength :
    pushforwardQuotientLength X x = reducedIntegralClosureQuotientLength X x := by
  obtain ⟨e⟩ :=
    pushforwardQuotient_nonempty_linearEquiv_reducedIntegralClosureQuotient X x
  exact e.length_eq

/-- The quotient also has the minimal-prime residue-field model, with the
same source-stalk scalar action and the same image of the source stalk. -/
theorem pushforwardQuotient_nonempty_linearEquiv_piResidueFieldsQuotient :
    Nonempty (pushforwardQuotient X x ≃ₗ[X.presheaf.stalk x]
      (integralClosure (X.presheaf.stalk x)
          ((q : minimalPrimes (X.presheaf.stalk x)) → q.1.ResidueField) ⧸
        (Algebra.linearMap (X.presheaf.stalk x)
          (integralClosure (X.presheaf.stalk x)
            ((q : minimalPrimes (X.presheaf.stalk x)) → q.1.ResidueField))).range)) := by
  obtain ⟨e⟩ := pushforward_nonempty_algEquiv_reducedIntegralClosure X x
  obtain ⟨f⟩ := reducedIntegralClosure_nonempty_algEquiv_piResidueFields X x
  exact ⟨SourceImageQuotient.equiv (e.trans f)⟩

/-- The residue-field quotient model has the same extended length. -/
theorem pushforwardQuotientLength_eq_piResidueFieldsQuotientLength :
    pushforwardQuotientLength X x =
      Module.length (X.presheaf.stalk x)
        (integralClosure (X.presheaf.stalk x)
            ((q : minimalPrimes (X.presheaf.stalk x)) → q.1.ResidueField) ⧸
          (Algebra.linearMap (X.presheaf.stalk x)
            (integralClosure (X.presheaf.stalk x)
              ((q : minimalPrimes (X.presheaf.stalk x)) → q.1.ResidueField))).range) := by
  obtain ⟨e⟩ := pushforwardQuotient_nonempty_linearEquiv_piResidueFieldsQuotient X x
  exact e.length_eq

omit [HasFiniteIrreducibleComponentsOnCompactOpens X] in
/-- For a reduced scheme the reduced local-ring model agrees with the usual
ring normalization. The quotient-by-nilradical equivalence and its induced
fraction-ring equivalence are canonical; no existence theorem selects data. -/
theorem reducedIntegralClosure_nonempty_algEquiv_normalizationRing [IsReduced X] :
    Nonempty (reducedIntegralClosure X x ≃ₐ[X.presheaf.stalk x]
      Normalization.normalizationRing (X.presheaf.stalk x)) := by
  let A := X.presheaf.stalk x
  let e : (A ⧸ _root_.nilradical A) ≃ₐ[A] A :=
    (Ideal.quotientEquivAlgOfEq A (nilradical_eq_zero (R := A))).trans
      (AlgEquiv.quotientBot A A)
  let f : reducedTotalQuotient X x ≃+* Localization.totalQuotientRing A :=
    IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  let g : reducedTotalQuotient X x ≃ₐ[A] Localization.totalQuotientRing A :=
    AlgEquiv.ofRingEquiv (f := f) fun r ↦ by
      change f (algebraMap (A ⧸ _root_.nilradical A) _
        (algebraMap A (A ⧸ _root_.nilradical A) r)) = _
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      exact congrArg (algebraMap A (Localization.totalQuotientRing A)) (e.commutes r)
  exact ⟨g.mapIntegralClosure⟩

/-- The public stalk comparison specializes to the usual ring normalization
when the scheme is reduced, without a curve or Nagata assumption. -/
theorem pushforward_nonempty_algEquiv_normalizationRing [IsReduced X] :
    Nonempty (pushforward X x ≃ₐ[X.presheaf.stalk x]
      Normalization.normalizationRing (X.presheaf.stalk x)) := by
  obtain ⟨e⟩ := pushforward_nonempty_algEquiv_reducedIntegralClosure X x
  obtain ⟨f⟩ := reducedIntegralClosure_nonempty_algEquiv_normalizationRing X x
  exact ⟨e.trans f⟩

/-- On a reduced scheme the normalization quotient has extended length equal
to the ring-theoretic delta invariant. Finiteness is a separate assertion. -/
theorem pushforwardQuotientLength_eq_deltaInvariant [IsReduced X] :
    pushforwardQuotientLength X x =
      Normalization.deltaInvariant (X.presheaf.stalk x) := by
  rw [pushforwardQuotientLength_eq_reducedIntegralClosureQuotientLength]
  obtain ⟨e⟩ := reducedIntegralClosure_nonempty_algEquiv_normalizationRing X x
  exact SourceImageQuotient.length_eq e

end AlgebraicGeometry.Scheme.Normalization.Stalk
