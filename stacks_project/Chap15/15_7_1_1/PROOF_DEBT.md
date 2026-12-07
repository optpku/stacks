# Item 15.7.1.1 API

This file is a tagged source recall of the module-category base-change square owned by
`stacks_project/Chap15/15_6_3_1.lean`; it does not define a second square or functor.

## API design reasons

| Checked API/view | Design reason |
|---|---|
| `moduleCatBaseChangeSquare` | Names the explicit `CatCommSqOver` built from four ring maps and their commutativity proof, which is the primitive categorical datum for this source item. |
| `moduleCatBaseChangeSquare f g p q hcomm` | Checks the universe-pinned specialization, ensuring the four ring-map directions elaborate without an inferred alternate algebra structure. |
| `moduleCatBaseChangeToCategoricalPullback` | Exposes the canonical functor derived from the square rather than defining another functor with extensionally equal object and morphism maps. |
| `moduleCatBaseChangeToCategoricalPullback f g p q hcomm` | Checks the specialized source functor into the categorical pullback. |
| `(moduleCatBaseChangeSquare ...).iso` | Makes explicit that the comparison between the two iterated extension-of-scalars routes is the square's stored canonical isomorphism. |
| `((moduleCatBaseChangeToCategoricalPullback ...).obj L).iso` | Verifies the object-level comparison is the component of the same canonical square isomorphism, not separately selected data. |

The four ring maps, the commutativity proof, and the module `L` remain explicit because they are
the mathematical inputs being sampled.  Ring structures are inferred.  No local instance or
notation is introduced.

The file directly imports the owner and `StacksCheckRecall`; the former public
`Mathlib.Tactic.Recall` import was unused and unnecessarily widened the exported dependency
surface.

## Proof and data manifest

This recall file contains no theorem, lemma, definition, instance, or structure.  It therefore
adds neither a `:= sorry` proof unit nor concrete data requiring `#print axioms`; those audits live
with `moduleCatBaseChangeSquare` and `moduleCatBaseChangeToCategoricalPullback` in their owner.
