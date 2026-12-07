# API Rationale: Lemma 15.96.8

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.Reduction.Pair.linear` | The general linear map packages the two boundary components without fixing source-specific surjectivity hypotheses. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Pair.identifiesWithProdSubmodules` | This predicate states that the canonical map realizes the product-submodule identification. |
| `CochainComplex.BerthelotOgus.Int.Reduction.pairLinear` | The source-facing specialization fixes the eta-reduction data and gives the concrete middle map directly. |
| `CochainComplex.BerthelotOgus.Int.Reduction.pairLinear_identifiesWithProdSubmodules_of_nonZeroDivisor` | Regularity and the stated surjectivity evidence are exactly what prove the specialized map has the desired identification property. |

The generic pair map/property form is retained below the eta specialization. Maps are concrete data;
identification is Prop-valued. The source convenience theorem avoids recreating the regularity and
boundary-range transport at each use.
