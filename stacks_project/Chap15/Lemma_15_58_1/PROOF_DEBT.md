# Lemma 15.58.1 integration

This facade recalls the canonical integer Koszul symmetry and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Koszul.symmetricCategory` | The symmetric structure is the canonical endpoint of the integer Koszul sign convention, so callers can infer it without installing a chapter-local alternative. |
| `CochainComplex.Koszul.braidedCategory` | The braided layer is exposed independently because some constructions need the braiding but not the stronger symmetry law. |
| `ComplexShape.upIntBraidingSigns` | This fine-grained instance owns the integer degree-sign calculation used to construct the braiding, keeping signs out of downstream tensor proofs. |
| `ComplexShape.upIntSymmetrySymmetry` | The separate sign-law instance proves that applying the braiding twice is the identity, exactly the extra input needed to upgrade braided to symmetric. |
