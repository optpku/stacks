# Proof Debt: minimal-prime localization product

`ReasLib/RingTheory/Ideal/MinimalPrime/Localization.lean` owns the indexed
minimal-prime consequences used by reduced rings.  The source chapter also
needs the product-map injection from the intersection of minimal primes; it is
kept here as a small ring-level proposition rather than as a source-specific
embedding package.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `minimalPrimes.algebraMap_injective` | 5/5 | The product map is the canonical coordinatewise algebra map, and the conclusion is exactly the reusable part of the reduced-ring argument.  It takes only `CommRing` and `IsReduced`; the field conclusion remains the separate existing `minimalPrimes.isField_localizationAtPrime` theorem. |

The theorem is proposition-valued, so its `:= sorry` body is proof debt only.
No product witness, chosen representatives, or new instance is introduced.

## Proof-unit manifest

| Declaration | File | Body | Reason |
| --- | --- | --- | --- |
| `minimalPrimes.algebraMap_injective` | `ReasLib/RingTheory/Ideal/MinimalPrime/Localization.lean` | `:= sorry` | Intersect the kernels of the at-minimal-prime localization maps and use reducedness to identify the intersection with `⊥`. |
| `algebraMap_embedding_into_product_of_fields` | `stacks_project/Chap10/Lemma_10_25_2.lean` | `:= sorry` | Preserve the source conjunction while delegating its atomic injection and field conclusions to the two owner theorems. |

The source-facing conjunction remains a chapter bridge rather than a second
proof owner. Later consumers should use the two atomic owner declarations
directly.
