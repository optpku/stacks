# Kähler quotient comparisons: API design and proof debt

## API classification

`KaehlerDifferential.Quotient` owns the conormal map for a surjective algebra
map and the comparison of differentials across nested quotient ideals.
`KaehlerDifferential.Quotient.Pow` is the reusable successive-power
specialization.  None of these statements depends on a Chapter 10 object.

The quotient action on `I.Cotangent` and its scalar tower are Mathlib's
canonical derived instances, so the conormal API requires no local instance
switching.  The only local instances in this family select
`BaseChange.factorAlgebra J K hJK` and its scalar tower.  They depend on the
inclusion proof `hJK`, so they cannot be global instances without hiding
theorem data in typeclass search.

## Concrete-data audit

`conormalToBaseChange`, `conormalToQuotient`, `BaseChange.factorAlgebra`,
`BaseChange.map`, and `Pow.baseChange` are assembled from canonical quotient,
cotangent, tensor-product, and Kähler maps.  The axiom checks at the ends of
the owner files confirm that these data declarations do not depend on
`sorryAx`.

## Exact proof-unit manifest

The following theorem bodies are exactly `:= sorry`:

1. `KaehlerDifferential.Quotient.conormalToBaseChange_toCotangent`
2. `KaehlerDifferential.Quotient.conormalToQuotient_toCotangent`
3. `KaehlerDifferential.Quotient.conormalToBaseChange_exact`
4. `KaehlerDifferential.Quotient.BaseChange.map_bijective_of_differential`
5. `KaehlerDifferential.Quotient.Pow.differentialVanishesMod`
6. `KaehlerDifferential.Quotient.Pow.baseChange_bijective`

All six obligations are proposition-valued.  No concrete map, equivalence, or
instance is selected through a proof placeholder.
