# Normal-ring local API

## Deferred proofs

- `IsNormalRing.local_iff`
- `IsNormalRing.instIsDomain_of_isLocalRing`

## Serre criterion

- `IsNormalRing.serreConditionR_one`
- `IsNormalRing.serreConditionS_two`
- `IsNormalRing.of_serre`
- `IsNormalRing.iff_serre`

The local characterization is proposition-valued; the underlying normal-ring owner remains
`ReasLib.RingTheory.Normal.Ring`.
## Finite-product normality (`030C`)

`IsNormalRing.tfae_integrallyClosed_finiteProduct` is the canonical owner for the finite-minimal-
prime decomposition criterion.  The namespace is chosen because the first TFAE entry is the
normal-ring predicate; the source's long root name remains a compatibility bridge in
`Chap10/Lemma_10_37_16.lean`.

- The assumptions `[IsReduced R] [Finite (minimalPrimes R)]` are source-faithful and are not
  replaced by stronger Noetherian hypotheses.
- The third clause keeps an explicit ring equivalence and pointwise `IsDomain`/
  `IsIntegrallyClosed` conditions.  It is a proposition-valued existence clause, not a public
  chosen product datum, so no witness is hidden behind a new definition.
- `IsNormalRing.pi` supplies the canonical finite-product direction; the converse and the relation
  to integral closedness are deferred as one Prop proof unit at statement stage.

| Declaration | File | Body |
|---|---|---|
| `IsNormalRing.tfae_integrallyClosed_finiteProduct` | `ReasLib/RingTheory/Normal/FiniteProduct.lean` | `:= sorry` |
| `normalRing_tfae_isIntegrallyClosed_isFiniteProductOfNormalDomains` | `stacks_project/Chap10/Lemma_10_37_16.lean` | `:= sorry` |
