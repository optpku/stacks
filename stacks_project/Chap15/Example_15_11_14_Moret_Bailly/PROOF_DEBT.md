# Example 15.11.14 (Moret-Bailly) API rationale

This file is the tagged chapter recall of
`ReasLib/RingTheory/Henselian/PadicTensorSquare.lean`; it introduces no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `padicInteger_tensor_self_not_henselianRing` | Records clause (1) directly on the principal ideal `(p)` in the tensor square. |
| `padicInteger_tensor_self_exists_nontrivial_idempotent_of_two_lt` | Gives the source's odd-prime existence clause without exposing auxiliary Hensel-lifting choices. |
| `padicInteger_tensor_self_moretBaillyIdempotent` | Retains the explicit source formula as inspectable data rather than replacing it by a bare existential witness. |
| `padicInteger_tensor_self_moretBaillyIdempotent_isIdempotent` | Lets later proofs use the explicit element and its law independently. |
| `padicInteger_tensor_self_pIdeal_eq_span` | Connects the canonical extended maximal ideal to the source's displayed principal ideal. |

The chapter file uses namespace-qualified owner names and adds no aliases, notation, or local
instances. The owner carries every deferred proposition and the concrete-data axiom audit.
