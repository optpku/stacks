# API Rationale: Lemma 15.119.2

| Recalled API | Design reason |
|---|---|
| `ShortComplex.ShortExact.determinantTensorIso` | A short exact sequence canonically identifies the middle determinant line with the tensor product of endpoint determinant lines. |
| `ShortComplex.ShortExact.existsUnique_determinantTensorIso` | Existence and uniqueness characterize the isomorphism by its exterior generators rather than by an implementation-dependent construction. |
| `ShortComplex.ShortExact.determinantTensorIso_spec` | The specification theorem is the concrete generator formula used in calculations. |
| `Module.Determinant.shortComplexOfExact` | Exact linear maps are packaged as a short complex so the categorical determinant theorem can be reused. |
| `Module.Determinant.shortComplexOfExact_shortExact` | The associated short complex receives its canonical short-exact proof separately from the data construction. |
| `Module.Determinant.tensorIsoOfExact` | The linear-map-facing convenience isomorphism hides the short-complex adapter from algebraic callers. |
| `Module.Determinant.tensorIsoOfExact_spec` | Its direct specification gives the source-facing formula without coercing through the categorical bundle. |

The canonical isomorphism is characterized by a unique specification.  Short-complex and direct
linear-map views coexist so neither categorical nor algebraic consumers must rebuild adapters.
