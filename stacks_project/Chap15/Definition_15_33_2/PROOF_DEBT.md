# Definition 15.33.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.IsLocalCompleteIntersection` | Owns the intrinsic Prop-valued existence of a finite Koszul-regular polynomial presentation. |
| `RingHom.IsLocalCompleteIntersection.finiteType` | Records the immediate finiteness consequence without exposing a witness presentation. |
| `RingHom.IsLocalCompleteIntersection.empty_polynomial_algEquiv` | Makes the empty polynomial algebra used by the identity example explicit data. |
| `RingHom.IsLocalCompleteIntersection.id` | Provides the canonical identity-map instance theorem. |

The existential presentation remains inside a Prop class; no chosen generators
are installed as typeclass or chapter-level data. The explicit empty
polynomial equivalence is owned by ReasLib and is verified separately from the
Prop proof that the identity map is a local complete intersection.
