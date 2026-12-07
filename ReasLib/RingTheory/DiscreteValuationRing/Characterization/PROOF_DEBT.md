# Proof Debt: Discrete Valuation Ring Characterizations

The owner contains no selected ring, valuation, generator, or normal-form witness.  All deferred
content is proposition-valued characterization or uniqueness proof debt.

## API design reasons

| Declaration family | Design reason |
| --- | --- |
| `maximalIdeal_eq_span_singleton_iff_irreducible` | Keeps the uniformizer statement at the canonical DVR owner and uses a concrete element `π`; no global choice of uniformizer is introduced. |
| `iff_regularLocalRing_dim_one` | Short canonical criterion under the natural domain assumptions; it is separate from the source TFAE so ordinary callers do not unpack existential typeclass witnesses. |
| `iff_maximalIdeal_isPrincipal` and `of_maximalIdeal_isPrincipal` | Preserve the necessary `maximalIdeal A ≠ ⊥` side condition inside the proposition and provide both rewrite and constructor views. |
| `iff_integrallyClosed_dim_one` and `of_integrallyClosed_dim_one` | Normal dimension-one criterion and its constructor are split for use with either an iff rewrite or an existing integrally closed instance. |
| `of_regularLocalRing_dim_one` | Accepts regular-locality as an explicit term, avoiding a temporary local instance at source-facing call sites. |
| `discreteValuationRing_tfae` | Retains the exact five source alternatives and their existential packaging; it is a compatibility statement, not the root owner. |
| `discreteValuationRing_iff_regularLocalRing_dim_one` | Thin source bridge for the existential domain formulation used by Chapter 10. |
| `existsUnique_unit_mul_pow` | Genuine existence-and-uniqueness theorem for a supplied uniformizer; it does not publish a selected unit/exponent decomposition. |

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Characterization` | `IsDiscreteValuationRing.iff_regularLocalRing_dim_one` | Specialize Mathlib's Noetherian-local-domain TFAE and identify the regular-local clause with the DVR clause. |
| `Characterization` | `IsDiscreteValuationRing.iff_maximalIdeal_isPrincipal` | Use the nonzero maximal-ideal clause and the canonical DVR TFAE to identify the principal ideal view. |
| `Characterization` | `IsDiscreteValuationRing.iff_integrallyClosed_dim_one` | Use the normal one-dimensional local-domain clause and the Dedekind/DVR equivalence. |
| `Characterization` | `IsDiscreteValuationRing.of_integrallyClosed_dim_one` | Construct the DVR instance from the normal one-dimensional clause. |
| `Characterization` | `IsDiscreteValuationRing.of_maximalIdeal_isPrincipal` | Construct the DVR instance from the nonzero principal maximal ideal. |
| `Characterization` | `IsDiscreteValuationRing.of_regularLocalRing_dim_one` | Use the regular-local instance to construct the DVR in dimension one. |
| `Characterization` | `IsDiscreteValuationRing.maximalIdeal_eq_span_singleton_iff_irreducible` | Apply Mathlib's `irreducible_iff_uniformizer` and reverse the displayed equality. |
| `Characterization` | `discreteValuationRing_tfae`, `discreteValuationRing_iff_regularLocalRing_dim_one` | Preserve the source-facing existential packaging and its five-way equivalence. |
| `Characterization` | `IsDiscreteValuationRing.existsUnique_unit_mul_pow` | Establish existence and uniqueness of the unit-times-uniformizer-power decomposition. |
