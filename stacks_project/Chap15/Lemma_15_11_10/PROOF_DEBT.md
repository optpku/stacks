# Lemma 15.11.10 API rationale

This file recalls the additive closure API from `ReasLib/RingTheory/Henselian/Add.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `inferInstance : HenselianRing A (I + I')` | Checks the ergonomic instance view: once both summand pairs are Henselian, the sum ideal has a unique canonical Henselian structure available to downstream inference. |
| `ideal_add_henselianRing` | Keeps the explicit theorem view for code that passes Henselianity as a proposition and should not depend on ambient instance synthesis. |

Providing both views follows the repository convention for canonical closure properties: the
theorem is composable proof data, while the instance removes repetitive pins in ordinary use.
