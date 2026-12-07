# Lemma 15.33.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.IsLocalCompleteIntersection.ofLocalizationSpanTarget` | Matches the source's arbitrary principal-open target cover. |
| `RingHom.IsLocalCompleteIntersection.ofLocalizationFiniteSpanTarget` | Supplies the finite-cover formulation directly. |
| `RingHom.ofLocalizationSpanTarget_iff_finite` | Connects the two standard generic locality interfaces instead of adding a property-specific equivalence. |

The chapter recalls both cover shapes but introduces no localized presentation,
cover witness, or local algebra instance.
