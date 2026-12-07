# Proof debt: Dedekind J-2 rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ2Ring.dedekindOfFractionRingCharZero` | Gives the generic canonical instance for every Dedekind domain with characteristic-zero fraction field.  The integer case is intentionally obtained from this instance rather than duplicated by a special `Z` theorem. |

The hypotheses are canonical typeclasses and the conclusion is a proposition-valued instance.  No
fraction-field equivalence or height-one prime is selected.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ2Ring.dedekindOfFractionRingCharZero` | `ReasLib/RingTheory/Regular/JRing/Dedekind.lean` | Use the dimension-at-most-one Nagata theorem and the characteristic-zero Nagata property of Dedekind domains. |

