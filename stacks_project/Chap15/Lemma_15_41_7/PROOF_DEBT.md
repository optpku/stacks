# Lemma 15.41.7 API rationale

This file recalls faithfully flat descent and its fiber comparison data; it has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.of_comp_of_faithfullyFlat` | States the final descent theorem with composite regularity and faithful flatness explicit, avoiding a bundled diagram predicate. |
| `RingHom.Regular.fiberBaseChange` | Names the canonical base-changed fiber algebra as data used by the proof and later consumers. |
| `RingHom.Regular.fiber_baseChange_algEquiv` | Exposes the canonical equivalence between fiber models independently of any regularity proposition. |
| `RingHom.Regular.fiber_baseChange_faithfullyFlat` | Records faithful flatness of the fiber comparison map as the atomic descent input. |

The non-Prop equivalence is audited separately from its properties. No inverse is selected from a
deferred theorem, and both mathematical hypotheses remain explicit.
