# API Rationale: 15.96.5.2

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.Bockstein.complex` | The Bockstein complex is canonical concrete data built from homology and the connecting operator. |
| `HomologicalComplex.Bockstein.complex_X` | The object formula exposes each degree of the complex for direct calculations. |
| `HomologicalComplex.Bockstein.complex_d` | The differential formula identifies the packaged differential with the Bockstein operator. |
| `HomologicalComplex.Bockstein.operator_sq` | Square-zero is the Prop-valued law that makes the operator a differential. |

The complex is defined once from explicit operator data, with component formulas and square-zero
proof exposed separately. The noncomputable section only consumes existing homology choices; it
does not select new chapter data.
