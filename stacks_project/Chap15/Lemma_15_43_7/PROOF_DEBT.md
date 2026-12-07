# Lemma 15.43.7 API rationale

This file specializes faithfully flat normality descent to maximal-ideal completion and has no
independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `RingHom.FaithfullyFlat.isNormalRing` | Reuses the generic explicit-map owner; the typed lambda records exactly the Noetherian local assumptions that make the completion map faithfully flat. |

No completion-specific wrapper or comparison equivalence is introduced.
