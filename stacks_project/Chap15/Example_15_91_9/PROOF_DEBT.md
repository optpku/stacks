# API Rationale: Example 15.91.9

| Recalled API | Design reason |
|---|---|
| `BeauvilleLaszloCounterexampleVar` | A named variable type gives the two presentations stable, inspectable polynomial coordinates rather than relying on anonymous finite indices. |
| `firstBeauvilleLaszloCounterexampleRelation` | The first relation family is concrete presentation data and is kept separate so its quotient and torsion witness can be reused independently. |
| `firstBeauvilleLaszloCounterexampleRing` | Naming the quotient ring makes the counterexample a reusable algebraic object instead of an existential proof artifact. |
| `secondBeauvilleLaszloCounterexampleRelation` | The second presentation is separate data because it demonstrates the dual failure mode, surjectivity rather than injectivity. |
| `secondBeauvilleLaszloCounterexampleRing` | The second quotient receives its own stable owner type for downstream computations and negative results. |
| `firstBeauvilleLaszloCounterexample_fPowerTorsionToExtension_not_injective` | This explicit proposition isolates the first obstruction at the sharp torsion-comparison map. |
| `secondBeauvilleLaszloCounterexample_fPowerTorsionToExtension_not_surjective` | This records the independent second obstruction without conflating it with failure of glueing. |
| `firstBeauvilleLaszloCounterexample_not_glueing_pair` | The ring-level consequence is exposed so users need not rebuild the Cech criterion from noninjectivity. |
| `secondBeauvilleLaszloCounterexample_completion_not_glueing_pair` | This packages the second torsion failure as the corresponding completion glueing failure. |
| `firstBeauvilleLaszloCounterexample_completion_not_flat` | Nonflatness is a separately useful negative conclusion and cannot be represented by an instance. |
| `secondBeauvilleLaszloCounterexample_completion_not_flat` | The parallel conclusion confirms that both concrete presentations obstruct ordinary flat descent. |

The owner separates concrete types and relation data from propositions about them. This is required
by the concrete-data discipline: quotient rings and relation families are defined without proof
placeholders, while every failure statement remains an ordinary explicit theorem.
