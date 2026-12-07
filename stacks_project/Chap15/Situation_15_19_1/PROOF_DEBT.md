# Situation 15.19.1 API rationale

This situation file introduces no new datum. It records the canonical tensor-base-change setup
used by the following lemmas.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `Module.restrictScalars R S M` | Uses the canonical restriction-of-scalars module on `M`, avoiding a duplicate local scalar action in the situation. |
| `Definition 10.14.1 #check` | Documents that the textbook tensor-map construction already has a source-facing recall; Situation 15.19.1 reuses its Mathlib owner rather than adding another wrapper. |
| `includeRight : R' ->ₐ[R] S'` | Names the canonical right inclusion into the tensor-product algebra, the map through which the base-change ring acts. |
| `TensorProduct.isPushout` | Records the universal pushout instance that justifies cancellation and scalar-tower comparisons without packaging a new square. |
| `M'` | Checks the canonical base-changed module abbreviation so later statements share one carrier and module structure. |
| `TensorProduct.mk S S' M 1` | Exposes the source-to-base-change linear map at tensor unit as the standard Mathlib construction. |
| `(TensorProduct.mk S S' M 1).restrictScalars R` | Provides the same map in the base-ring linear category needed by source comparisons, using restriction rather than redefining it. |
| `Algebra.IsPushout.cancelBaseChange R R' S S' M` | Supplies the canonical pushout cancellation equivalence between the two base-change models. |
| `TensorProduct.comm R R' M` | Records the standard tensor-factor swap needed to match the source's displayed `M tensor R'` orientation. |

The fixed algebra ideal remains explicit for subsequent lemmas even though these setup checks do
not consume it. The opt-in right-algebra scope prevents a global conflict with the left action.
