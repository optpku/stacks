# Lemma 15.46.2 recall audit

| Recalled API | Design reason |
| --- | --- |
| `FieldExtension.PBasis.differentials` | Names the explicit family `D k K ∘ x` shared by all four clauses. |
| `FieldExtension.PBasis.isIndependent_iff_differentials` | Makes p-independence a direct linear-independence criterion. |
| `FieldExtension.PBasis.exists_extension` | Keeps the enlarged index, family, and embedding existential because the source asserts existence rather than a canonical choice. |
| `FieldExtension.PBasis.exists_basis` | Likewise exposes existence of some p-basis without selecting one as public data. |
| `FieldExtension.PBasis.isBasis_iff_differentials` | Packages differential independence and spanning as the exact p-basis criterion. |

The facade does not expose `Module.Basis` or coordinate-derivation data built
from deferred proofs; consumers use the proposition-level criterion until
those proofs are implemented. Both owner imports are public. There are no
`:= sorry` proof units in this source file.
