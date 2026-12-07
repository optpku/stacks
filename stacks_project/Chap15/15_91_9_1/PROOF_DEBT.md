# API Rationale: 15.91.9.1

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloModuleCechAlpha` | The left map is concrete transported tensor-image data and is exposed independently because injectivity is one of the glueability obstructions. |
| `beauvilleLaszloModuleCechBeta` | The right map is separately exposed because its range and surjectivity control middle and right exactness. |
| `beauvilleLaszloModuleCechSequence` | Packaging both maps into `ShortComplex (ModuleCat R)` provides the canonical categorical interface and stores their zero-composite law once. |

The ring, target algebra, module, and element remain explicit mathematical inputs. No additional
scalar instances are installed; the existing `Algebra R R'` and `Module R M` instances determine
the transported sequence unambiguously.
