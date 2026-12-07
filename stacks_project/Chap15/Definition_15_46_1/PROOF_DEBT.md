# Definition 15.46.1 recall audit

| Recalled API | Design reason |
| --- | --- |
| `FieldExtension.Frobenius.subfield` | Uses the canonical Frobenius range as the p-th-power subfield. |
| `FieldExtension.Frobenius.compositum` | Owns the compositum of the base image and p-th powers independently of p-bases. |
| `FieldExtension.PBasis.monomial` | Makes restricted `Fin p` exponents explicit without exporting a competing caret notation. |
| `FieldExtension.PBasis.IsIndependent` | Defines p-independence by linear independence of the restricted monomials over the compositum. |
| `FieldExtension.PBasis.IsBasis` | Adds exactly the field-generation condition to p-independence. |
| `FieldExtension.PBasis.isBasis_iff_monomial_span` | Supplies the module-span presentation needed by linear-algebra consumers. |

The owner import is public, so downstream files use the mathematical
namespaces rather than this chapter facade. There are no `:= sorry` proof units
in the source file.
