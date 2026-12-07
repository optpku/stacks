# API Rationale: Lemma 15.82.11

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.localizationAway_from_localizedBase` | Transports bounded relative pseudo-coherence from an already localized finite-type base. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.localizationAway_from_localizedBase` | Unbounded localization companion. |

The method is attached to the relative predicate and keeps the element and localized-base data
explicit; no localized algebra instance is installed by the facade.
