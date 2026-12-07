# API Rationale: Lemma 15.82.12

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_torIndependentBaseChange` | Bounded relative pseudo-coherence under a Tor-independent base-change square. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_torIndependentBaseChange` | Unbounded companion using the same canonical base-change object. |

Tor independence is an explicit proposition at the square boundary.  The owner reuses the shared
base-change construction rather than selecting a new tensor-product comparison in this chapter.
