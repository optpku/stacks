# Henselian zero-locus invariance proof debt

This leaf provides the source-facing bridge that henselianity of a pair depends
only on the closed subset cut out by its ideal.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `henselianRing_iff_of_zeroLocus_eq` | 5/5 | The iff lets geometric spectrum arguments replace an ideal by any ideal with the same zero locus, without exposing the radical/idempotent implementation route.  Both ideals stay explicit so the bridge is symmetric and composable. |

Only `[CommRing A]` is needed for the prime spectrum and henselian-pair
predicate; no Noetherian, local, or finite-generation assumption is inserted.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Henselian/ZeroLocus.lean` | `henselianRing_iff_of_zeroLocus_eq` | `:= sorry` | pending |

The historical Lemma 15.11.7 file contained a completed radical and
idempotent-lifting proof.  This is proof-migration debt for the symmetric
zero-locus API; the declaration is proposition-valued and publishes no lifted
idempotent.
