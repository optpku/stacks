# API Rationale: Lemma 15.76.4

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPseudoCoherent.extension_iff` | Reflection and preservation of pseudo-coherence across the stated nilpotent quotient, in one symmetric interface. |
| `DerivedCategory.IsPseudoCoherent.extension` | One-way extension theorem for consumers that do not need the stronger reflection hypotheses. |

The explicit ring homomorphism is retained by the owner, avoiding reliance on a chapter-local algebra
instance.
