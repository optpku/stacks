# Integral maps in surjective ring pullbacks

## API design reason

`SurjectiveRingPullbackSituation.bprimeToAprime_isIntegral` is the sole public theorem in
`ReasLib/RingTheory/Pullback/Integral.lean`.  The namespace supplies the pullback construction and
the theorem accepts only the two mathematical inputs that vary: the situation `S` and the explicit
integrality proof for `S.toA`.  Its conclusion uses the canonical `RingHom.IsIntegral` predicate on
the already-owned projection rather than introducing an algebra instance or a second map.

The commutative-ring structures remain inferred.  Surjectivity of `S.fromAprime`, commutativity of
the square, and the canonical pullback ring are fields or derived API of `S`, so repeating them as
arguments would create inconsistent sources of structure.  The integrality proof remains explicit
because it is theorem evidence supplied by the caller, not canonical ambient instance data.

The elementwise facts used by the intended proof are deliberately not public API: representing a
compatible pair in the pullback, treating a kernel element as a correction term, and lifting a
monic polynomial through the surjection are proof steps with no independent repository consumer.
They should be local lemmas when the proof is filled, leaving downstream code independent of that
particular polynomial-lifting route.

## Proof-unit manifest

The declaration
`SurjectiveRingPullbackSituation.bprimeToAprime_isIntegral` in
`ReasLib/RingTheory/Pullback/Integral.lean` has body exactly `:= sorry`.

The leaf introduces no concrete data, instance, map, equivalence, or structure.  Its imports are
the pullback-situation owner and Mathlib's canonical integral-ring-hom API, which are precisely the
objects appearing in its public type.
