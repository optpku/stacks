# Lemma 15.36.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `dense_iInter_open_of_complete_linearlyTopologizedAddGroup` | Matches the source's linearly topologized abelian-group hypotheses exactly. |
| `dense_iInter_open_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` | Exposes the stronger theorem that does not require linear topology. |
| `baireSpace_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` | Makes the underlying canonical `BaireSpace` bridge available independently of a particular family of open sets. |

Completeness is pinned to the right uniformity of the topological additive
group. The owner introduces no metric, countable basis enumeration, or selected
point.
