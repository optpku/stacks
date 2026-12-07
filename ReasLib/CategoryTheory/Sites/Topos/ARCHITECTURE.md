# Topos comparison architecture

The Topos subtree owns site-level adjunctions and comparison maps. The canonical
cocontinuous-to-continuous comparison has an isomorphism with concrete maps in both directions:

```text
comparisonIso (native hom + inv) -> comparison (its hom) -> IsIso instance
supplied iso + hom_eq -> ComparisonIso -> uniqueness/spec bridges
```

`Functor.CocontinuousPullback.comparisonIso` is the canonical isomorphism. Its components compose
native continuous-pushforward/sheafification compatibility with the inverse of the mapped
`sheafificationIso`. Its forward map is `CocontinuousPullback.comparison`, as recorded by
`comparisonIso_hom`; the `IsIso` instance is derived from this actual isomorphism.

`CocontinuousPullback.ComparisonIso` remains an input presentation for a supplied concrete
isomorphism and an equation identifying its forward map with the canonical comparison. The
`iso` and `hom_eq` fields, the `ofIso` constructor, and the `eq` uniqueness theorem are separately
tagged as consumer entry points.

Consumers needing the canonical inverse use `comparisonIso`. Consumers supplying an
isomorphism with a forward-map certificate use `ComparisonIso.ofIso`. Consumers needing only
invertibility use the `IsIso` instance, while the canonical forward map remains available as
`comparison`. Inherited-topology comparisons specialize the native isomorphism and evaluate
its actual components.

The remaining Topos files follow the same rule: construction, object/map computations, and
coherence are separate leaves, while unsuffixed modules are import aggregates. Source chapters
should recall these owners rather than introduce a site-specific comparison alias.
