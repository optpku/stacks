# Proof Debt: Kummer Root Extensions

This manifest records the proposition-valued obligations in the reusable owner for tag `09EX`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `DVR.Kummer.root_pow` | Evaluate the defining polynomial at `AdjoinRoot.root`. | `:= sorry` proposition |
| `DVR.Kummer.root_mem_rootRing` | Apply the generator inclusion into `Algebra.adjoin`. | `:= sorry` proposition |
| `DVR.Kummer.isResidueNonpower_iff` | Rewrite nonmembership in a function range as a pointwise inequality. | `:= sorry` proposition |
| `DVR.Kummer.not_mem_powerRange` | Pull a hypothetical fraction-field root into the integrally closed DVR and reduce its power equation to the residue field. | `:= sorry` proposition |
| `DVR.Kummer.pow_ne` | Specialize the range nonmembership theorem to one candidate root. | `:= sorry` proposition |
| `DVR.Kummer.polynomial_irreducible` | Apply the prime-degree `X ^ p - C a` irreducibility criterion to `pow_ne`. | `:= sorry` proposition |
| `DVR.Kummer.polynomialIrreducible` | Package `polynomial_irreducible` as a `Fact`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.rootRingIsIntegral` | Prove the distinguished root integral from its power equation and use integrality of `Algebra.adjoin`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.rootRingIsFractionRing` | Represent elements polynomially, clear finitely many fraction-field denominators, and apply `IsFractionRing.of_field`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.rootRingIsIntegralClosure` | Combine integrality, the fraction-field presentation, and integrally closedness supplied by the private special-fiber DVR argument. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.normalization_eq_rootRing` | Compare the two integral-closure presentations elementwise using `IsIntegralClosure.isIntegral_iff`. | `:= sorry` proposition |
| `DVR.Kummer.rootRingIsDVR` | Identify the special fiber with the irreducible residue Kummer quotient, derive locality and a principal nonzero maximal ideal, and use `discreteValuationRing_tfae`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.rootRingIsExtension` | Package integrality/locality and injectivity of the root-ring inclusion. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.rootRingWeaklyUnramified` | Rewrite the special-fiber maximal-ideal equality with `weaklyUnramified_iff_map_maximalIdeal`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.normalizationIsDVR` | Transport the root-ring DVR fact across `normalization_eq_rootRing`. | `:= sorry` proposition-valued instance |
| `DVR.Kummer.normalizationExtension` | Use the canonical integral-closure extension instance after installing the field, domain, and DVR facts. | `:= sorry` proposition |
| `DVR.Kummer.rootRing_isDVR` | Install the explicit residue-nonpower `Fact` and infer the canonical root-ring DVR instance. | `:= sorry` proposition |
| `DVR.Kummer.rootRing_weaklyUnramified` | Install the explicit residue-nonpower `Fact` and use the canonical weakly-unramified instance. | `:= sorry` proposition |
| `DVR.Kummer.normalization_isDVR` | Install the explicit residue-nonpower `Fact` and use the canonical normalization DVR instance. | `:= sorry` proposition |
| `DVR.Kummer.normalization_isExtension` | Install the explicit residue-nonpower `Fact` and apply `normalizationExtension`. | `:= sorry` proposition |
| `DVR.Kummer.normalization_weaklyUnramified` | Transport weak unramifiedness from the root-ring presentation to the normalization while pinning the named extension witness. | `:= sorry` proposition |

## Dependency order

The future proof should factor the special-fiber argument into one private lemma placed before both
`rootRingIsIntegralClosure` and `rootRingIsDVR`.  This avoids a circular public dependency:
the integral-closure instance uses the resulting integrally closed root ring, while the public DVR
instance merely exposes the same private result.

## Data audit

`polynomial`, `RootExtension`, `root`, and `RootRing` are explicit definitions built from
`Polynomial`, `AdjoinRoot`, and `Algebra.adjoin`; their non-Prop payload does not use `sorry`.
`IsResidueNonpower` is a direct proposition.  Every deferred declaration above is Prop-valued,
including all typeclass instances.  No root, subalgebra, field carrier, normalization, or quotient
map is selected by proof debt.  The four data owners are audited by the `#print axioms` commands at
the end of the Lean file.
