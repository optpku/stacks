# Integration Note: Lemma 15.66.2

The chapter file owns no new theorem or data.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.FilteredColimitExtCriterion` | Packages the strict-degree and boundary conditions once for arbitrary derived objects. |
| `DerivedCategory.Minus.FilteredColimitExtCriterion` | Reuses that proposition through the bounded-above object's `obj` field. |
| `DerivedCategory.Minus.isMPseudoCoherent_iff_filteredColimitExt` | Places the converse in `D^-`, where bounded-above induction is mathematically available. |

The facade preserves tag `0G8X`; proof ownership remains in the ReasLib filtered-colimit Ext leaf.
