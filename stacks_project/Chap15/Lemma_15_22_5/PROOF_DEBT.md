# Lemma 15.22.5 API rationale

This file is a tagged specialization of the exact-sequence torsion-free owner and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsTorsionFree.of_exact_of_injective` | Keeps only exactness and injectivity, the hypotheses actually needed to transfer torsion-freeness to the middle term; the source's surjectivity argument is accepted but deliberately unused in the typed view. |

The reusable theorem works over an arbitrary ring. End-term torsion-freeness remains canonical
instance data, while facts about the selected maps stay explicit.
