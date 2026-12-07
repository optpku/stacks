# API Rationale: 15.96.5.1

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.Bockstein.integralOperator_comp_reduction` | The equation identifies the integral Bockstein operator after reduction and is the precise bridge between the two chain-level constructions. |
| `HomologicalComplex.HomologySequence.δ_naturality` | Naturality of the connecting morphism is the generic homological primitive from which the source square follows. |

The source recalls the specialized operator equation alongside its general naturality owner rather
than defining another Bockstein map. `nonZeroDivisors` is opened only for notation, and no local
operator or instance is introduced.
