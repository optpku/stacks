# Integration Note: Lemma 15.66.1

The chapter file is a tagged recall facade with no local proof units.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.Ext.addCommGrpFunctor` | Existing canonical Ext data owns the functor and the filtered-colimit comparison morphism. |
| `IsMPseudoCoherent.extFilteredColimitComparison_isIso` | Separates the strict range `n < -m`, where the comparison is invertible. |
| `IsMPseudoCoherent.extFilteredColimitComparison_mono` | Records the sharp boundary result at `n = -m` without strengthening it to an isomorphism. |

All proof debt is owned by
`ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.FilteredColimitExt`; the source file adds
only `0G8W` cross-reference checks.
