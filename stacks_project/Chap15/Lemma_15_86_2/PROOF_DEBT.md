# API Rationale: Lemma 15.86.2

| Recalled API | Design reason |
|---|---|
| `Algebra.Presentation.naiveCotangentBaseChangeMap` | Canonical chain-level map for a fixed presentation. |
| `Algebra.Presentation.naiveCotangentBaseChangeH1Comparison` | Induced degree-minus-one homology map exposed for direct calculations. |
| `Algebra.Presentation.naiveCotangentBaseChangeH1Comparison_surjective` | Surjectivity proposition attached to the explicit presentation-level map. |
| `Algebra.H1Cotangent.baseChangeDegreeZeroComparison_bijective` | Degree-zero bijectivity statement where no extra map name is needed beyond the canonical comparison. |
| `Algebra.H1Cotangent.baseChangeComparison` | Presentation-independent canonical degree-minus-one comparison. |
| `Algebra.H1Cotangent.baseChangeComparison_surjective` | Surjectivity of the canonical `H1` comparison. |

Presentation-level maps support proof reduction, while `H1Cotangent` owns the invariant comparison.
Map data and surjectivity/bijectivity evidence remain separate APIs.
