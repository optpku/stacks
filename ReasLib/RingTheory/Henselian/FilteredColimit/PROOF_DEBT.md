# Proof debt: filtered G-ring approximations

## API design

| Declaration | API reason |
|---|---|
| `HenselianLocalRing.exists_filteredColimit_isGRing` | Lemma 15.50.13 asserts existence of an entire directed presentation, so the stages, transition maps, direct-limit equivalence, and their instances remain existential witnesses.  The theorem does not select persistent public data.  Requiring local transition maps in the final clause keeps the reusable approximation package semantically complete. |

The ambient henselian local ring is the only explicit primary input.  Ordering, nonemptiness,
directedness, ring structures, G-ring facts, and directed-system laws belong to the existential
presentation and therefore are not ambient instances or separate global declarations.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `HenselianLocalRing.exists_filteredColimit_isGRing` | `ReasLib/RingTheory/Henselian/FilteredColimit/GRing.lean` | Construct the filtered system of henselian local G-ring approximations and identify its ring direct limit with `A`. |

