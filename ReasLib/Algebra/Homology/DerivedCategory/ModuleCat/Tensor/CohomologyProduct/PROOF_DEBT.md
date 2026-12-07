# Proof Debt: Cohomology products on derived module categories

This leaf owns the chain-level and derived cohomology products used by tag `068H`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `cycleTensorToComponent_d_eq_zero` | Isolates the exact cycle equation needed by the first homology quotient factorization. It is a proposition, not replacement product data. |
| `cochainCohomologyProduct` | Builds the actual chain-level product by two successive homology factorizations. Naming this morphism avoids postulating an opaque pairing at the derived level. |
| `preimageTensorIso` | Composes the selected preimage, homotopy localization, monoidal localization, and explicit derived-tensor model comparisons. Every transport is visible in the data expression. |
| `derivedCohomologyProduct` | Transports the chain-level product through the explicit preimage comparison and is the single derived product owner used by Tor pairing and multiplication. |

The monoidal derived-tensor model `T` is explicit because it determines the concrete comparison
isomorphism. Monoidal structures remain typeclass parameters because they are coherent ambient
categorical structure. `HasDerivedCategory.standard` is only a local elaboration pin ensuring all
quotient functors refer to the same canonical standard model.

## Proof-unit manifest

In
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/CohomologyProduct.lean`:

- `CategoryTheory.cycleTensorToComponent_d_eq_zero` has body exactly `:= sorry`;
- the local proposition `hg0` inside `CategoryTheory.cochainCohomologyProduct` has body `by sorry`;
- the local proposition `hg1'` inside `CategoryTheory.cochainCohomologyProduct` has body `by sorry`.

The latter two facts say that boundaries in each input factor map to zero and are used only by
`ShortComplex.descHomology`. `preimageTensorIso` and `derivedCohomologyProduct` are complete
explicit data expressions. They may inherit `sorryAx` through the listed proposition laws and
lower-level monoidal comparison certificates, but no whole isomorphism or morphism is supplied by
`sorry`.
