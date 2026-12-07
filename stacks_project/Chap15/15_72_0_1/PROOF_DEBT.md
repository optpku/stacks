# API rationale: Equation 15.72.0.1

This facade defines no data or proof unit.

| Recalled API | Design reason |
|---|---|
| `CochainComplex.HomComplex.homologyAddEquiv.trans homAddEquiv` | The single checked interface composes Mathlib's canonical Hom-complex cohomology equivalence with the quotient-class identification to shifted homotopy-category morphisms, avoiding a duplicate chapter equivalence. |
