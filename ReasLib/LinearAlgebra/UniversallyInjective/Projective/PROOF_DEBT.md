# Universal injectivity between projective modules: API design and proof debt

This leaf owns the reusable criterion behind Lemma 15.15.3 (`05GP`).

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.UniversallyInjective.iff_injective_of_projective_of_annihilator` | 5/5 | The theorem is stated in the namespace of the conclusion predicate and accepts the ring property as an explicit higher-order hypothesis. It therefore applies beyond auto-associated rings and does not introduce a second class for property `(P)`. | `:= sorry` |

Projectivity of the source and target is bracketed canonical module structure. The annihilator
condition remains an explicit proposition because it is a selected global hypothesis on `R`, not
an existing canonical typeclass. The two module universes are independent, while the universal
base-change universe is fixed explicitly in the result; this avoids an artificial same-universe
restriction. No tensor algebra, local instance, or quotient representative appears in the public
surface.

## Exact proof-unit manifest

The only deferred declaration is
`LinearMap.UniversallyInjective.iff_injective_of_projective_of_annihilator` in
`ReasLib/LinearAlgebra/UniversallyInjective/Projective.lean`, with body exactly `:= sorry`. Prove
the nontrivial direction by reducing failure of tensor injectivity to a proper finitely generated
coefficient ideal and contradicting the assumed nonzero annihilator property.

The chapter version already contained a complete body for the main equivalence, built from a
finite-support stabilization argument, but five internal finite-free splitting/coordinate helpers
were still deferred.  This row consolidates that transitive proof debt at the reusable theorem;
filling it should preserve the completed outer argument rather than introducing a second route.
