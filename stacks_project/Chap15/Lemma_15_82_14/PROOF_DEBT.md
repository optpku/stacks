# API Rationale: Lemma 15.82.14

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.IsMPseudoCoherentRelativeTo.extension_of_flat_of_isPseudoCoherentRingMap` | Module-level scalar extension using flatness to agree with derived extension for the bounded predicate. |
| `CategoryTheory.ModuleCat.IsPseudoCoherentRelativeTo.extension_of_flat_of_isPseudoCoherentRingMap` | Unbounded module-level companion. |

Flatness is required only at the ordinary-versus-derived tensor comparison.  Keeping it in these
module specializations leaves the derived APIs of Lemma 15.82.13 at their weaker boundary.
