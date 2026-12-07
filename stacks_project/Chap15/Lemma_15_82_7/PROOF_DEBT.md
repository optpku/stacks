# API Rationale: Lemma 15.82.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.Module.IsMPseudoCoherentRelativeTo.zero_iff_finite` | Identifies the degree-zero bound with the canonical module-finiteness predicate. |
| `CategoryTheory.Module.IsMPseudoCoherentRelativeTo.minusOne_iff_finitePresentationRelativeTo` | Identifies the next bound with relative finite presentation without duplicating that predicate. |
| `CategoryTheory.Module.IsMPseudoCoherentRelativeTo.neg_iff_hasLengthFiniteFreeResolutionRelativeTo` | Numeric negative bound expressed by a finite free resolution of the corresponding length. |
| `CategoryTheory.Module.IsPseudoCoherentRelativeTo.iff_hasFiniteFreeResolutionRelativeTo` | Unbounded criterion expressed by a degreewise finite free resolution. |

These equivalences connect the derived predicate to existing module invariants; resolution choices
remain existential propositions rather than selected global data.
