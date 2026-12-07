# Fibred pullback architecture

This directory owns base change of a fibred category along an arbitrary functor.  The root
construction is deliberately topology-free: continuity and stack hypotheses describe later
closure properties, not the underlying categorical pullback.

## Object before action

`FiberedCategoryOver.pullback u X` is the bundled object whose total category is
`CategoricalPullback u X.p` and whose projection is `π₁ u X.p`.  The `pullback_total` and
`pullback_p` lemmas are part of this data interface.  Consumers should use them instead of
unfolding `FiberedCategoryOver.ofFunctor`, so the representation can change without changing
fiber, map, or stack proofs.

`Pullback/Map` separately owns the action on morphisms and `2`-cells.  `Pullback/Pseudofunctor`
adds identity/composition comparisons only after the object and hom-category actions exist.
`Pullback/Comparison` owns comparison maps with other pullback presentations.  Keeping these
leaves separate avoids importing coherence when a proof only needs the pulled-back projection.

## Property specializations

Fibredness comes from the categorical-pullback cleavage owner in
`CategoricalPullback/Cleavage`; no local `letI` should reconstruct it.  Stack closure belongs in
`Stack/Pullback`, because it additionally uses a topology and continuity.  The notation `u ᵖ X`
therefore denotes the neutral object and does not encode a morphism-of-sites package.

The `04WE` tag identifies the reusable object and its structural readouts corresponding to the
source definition.  It does not make the source chapter an owner, and dependencies remain

```text
categorical pullback -> fibred pullback -> stack pullback -> Chap08 recall
```
