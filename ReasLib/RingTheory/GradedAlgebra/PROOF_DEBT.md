# Graded-algebra aggregate import memory

## Integration decisions

| Surface | Action | Reason |
| --- | --- | --- |
| `ReasLib.RingTheory.GradedAlgebra.DegreeZero`, `GeneratedBy`, `DegreeOne`, `Quotient` | `promote` | These leaves are the neutral foundational owners and remain independently importable. |
| `ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization` | `keep_source` | The umbrella preserves the convenient theme-level import for localization users, while its chart/module/model leaves remain separately addressable. |
| Chap10 imports of individual graded-algebra leaves | `reuse_existing` | Source files should import the smallest owner they consume rather than depend on this aggregate. |

## API design reasons

- The aggregate is an import convenience, not a namespace owner and not a place for aliases.  All
  mathematical declarations live in the leaves.
- `HomogeneousLocalization` currently re-exports the presentation `Model` through its umbrella.  That
  is useful for the localization chapter, but it is intentionally not a reason for Hilbert, K0, or
  degreewise consumers to import the aggregate; those consumers should use `FiniteType`, `GeneratedBy`,
  `DegreeOne`, or the specific localization leaf directly.
- Keeping the leaf imports public makes dependency direction one-way: ReasLib owns the generic API,
  and Chap10 provides only recall facades.

## Deferred obligations

This file contains no declarations or proof debt; the record documents import-layer intent only.
