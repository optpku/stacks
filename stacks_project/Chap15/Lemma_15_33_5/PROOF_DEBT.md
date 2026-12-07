# Lemma 15.33.5 API rationale

This file is a canonical recall of the syntomic characterization and has no independent proof
units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `RingHom.Syntomic.iff_flat_and_isLocalCompleteIntersection` | Records the ordinary map-first rewrite surface used by downstream proofs: syntomicity is exactly flatness plus local complete intersection. |
| `@RingHom.Syntomic.iff_flat_and_isLocalCompleteIntersection` | Samples the fully explicit declaration type, making its ring universes, structures, and map parameter visible for API-boundary auditing. |

Both checks intentionally target one owner from two elaboration views. The equivalence introduces
no polynomial presentation or auxiliary algebra structure.
