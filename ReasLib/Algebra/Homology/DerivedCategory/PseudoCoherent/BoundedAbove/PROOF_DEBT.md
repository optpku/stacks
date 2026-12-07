# Proof Debt: Bounded-above termwise pseudo-coherence

## API design reasons

| Owner API | Design reason |
|---|---|
| `CochainComplex.isMPseudoCoherent_of_boundedAbove_of_termwise` | Uses the canonical bounded-above predicate plus the degree-dependent bound `m-i`; this exposes the induction invariant without choosing a truncation model. |

The complex, cutoff, boundedness proof, and termwise family are explicit theorem inputs rather
than instances. The theorem body is exactly `:= sorry`, and its target is a proposition.
