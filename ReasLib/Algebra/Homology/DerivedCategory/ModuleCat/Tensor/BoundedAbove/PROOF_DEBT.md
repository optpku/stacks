# Proof Debt: bounded-above derived tensor existence

This leaf exports proposition-valued existence statements only.  In particular, neither theorem
uses a placeholder to select a total left-derived functor, a resolution, or a comparison
isomorphism.  Those data should be introduced only by a future explicit model owner.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `ModuleCat.BoundedAbove.tensorRight_hasLeftDerived` | The fixed module `M` is explicit because it determines the tensor functor. The `BoundedAbove` namespace records the source homotopy category and prevents this statement from being mistaken for an unbounded derived-tensor instance. The result is a `HasLeftDerivedFunctor` proposition rather than a selected functor. | Build bounded-above flat/projective replacements and prove that fixed-factor tensoring sends the relevant quasi-isomorphisms between those models to quasi-isomorphisms. |
| `ModuleCat.BoundedAbove.extendScalars_hasLeftDerived` | Extension of scalars is exposed separately because the algebra map determines a change-of-rings functor rather than merely a tensor endofunctor. The base and target rings may live in different universes; commutativity and `Algebra R A` are exactly the assumptions of the canonical extension functor used here. | Identify extension of scalars with tensoring by `A` over `R`, then reuse the bounded-above fixed-factor derived-existence mechanism. |

Both declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/BoundedAbove.lean` have body exactly
`:= sorry`; they are the complete proof units for tags 064G and 064H.
