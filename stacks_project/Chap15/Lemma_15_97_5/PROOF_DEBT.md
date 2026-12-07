# API Rationale: Lemma 15.97.5

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.term_finiteLocallyFreeOfRank` | The generic theorem computes finite local freeness and rank of each eta term from the decomposition hypotheses. |
| `CochainComplex.BerthelotOgus.Int.Pair.pairLinear_isSplitMono` | The specialized pair map is a split monomorphism, exposing the actual map used in the eta decomposition. |
| `CochainComplex.BerthelotOgus.Int.term_finiteLocallyFreeOfRank_of_isPrincipal` | Principal-ideal hypotheses discharge the generic decomposition setup for the common source case. |
| `CochainComplex.BerthelotOgus.Int.Pair.linear_isSplitMono` | The general linear pair map owns the reusable splitting theorem below the eta specialization. |
| `CochainComplex.BerthelotOgus.Int.Pair.pairLinear_isSplitMono_of_isPrincipal` | The principal convenience theorem avoids reconstructing range and generator witnesses at each call. |

The API retains both the general pair-linear core and source-facing eta/principal specializations.
Split-monomorphism is a property of canonical maps; no arbitrary retraction is exported as a
chapter-selected datum.
