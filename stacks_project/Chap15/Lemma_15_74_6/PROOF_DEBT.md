# API Rationale: Lemma 15.74.6

| Recalled API | Design reason |
|---|---|
| `InternalHom.unitOf` | Canonical unit of the derived tensor/internal-Hom adjunction. |
| `InternalHom.unitOf_natural_left` | Naturality in the first variable of the unit. |
| `InternalHom.unitOf_natural_right` | Naturality in the second variable of the unit. |
| `InternalHom.counitOf` | Companion counit view used when a source argument is expressed through the adjunction inverse. |

The unit and counit remain owner data/morphism APIs.  No chapter-local adjunction instance or proof
body is introduced.
