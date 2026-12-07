# Projective universal-injectivity criteria: API design and proof debt

This leaf owns the five-way equivalence of Lemma 15.15.4 (`05GQ`).

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.UniversallyInjective.properFGIdealAnnihilator_tfae` | 5/5 | A single `List.TFAE` preserves the source's symmetric five-condition interface while every clause uses canonical owners: annihilator, universal injectivity, quotient projectivity, `IsComplemented`, and a split linear map. | `:= sorry` |

The clauses retain their independent quantifiers and structural module instances.  The module
carrier universe is normalized to `max u v`; this is a presentation constraint for one TFAE list,
not an additional mathematical hypothesis.  No complement, retraction, or basis is selected as
public data.

## Exact proof-unit manifest

The only deferred declaration is
`LinearMap.UniversallyInjective.properFGIdealAnnihilator_tfae` in
`ReasLib/LinearAlgebra/UniversallyInjective/Projective/TFAE.lean`, with body exactly `:= sorry`.
Its immediate proof strategy records the canonical five-cycle and the required universe
transport.

The original chapter theorem had a complete proof of this cycle.  This is therefore migration
debt: move the existing argument to the ReasLib owner while replacing chapter-local helper names
with the canonical APIs named in the strategy.
