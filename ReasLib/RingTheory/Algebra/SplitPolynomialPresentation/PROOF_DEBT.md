# Split polynomial presentations: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Algebra.exists_finiteFree_baseChange_surjective_splitPolynomialQuotient` | 5/5 | The theorem keeps the finite coordinate number, base extension, split roots, and quotient map in one existential package because none of these witnesses is canonical.  It exposes exactly the reusable output: an injective finite free base change, separately split monic relations, and a surjective algebra map to `R' tensor[R] S`. | `:= sorry` |

The only input finiteness hypothesis is `[Module.Finite R S]`; Noetherianity, locality, reducedness,
and finite presentation are not required by this construction.  Injectivity is an explicit
proposition inside the existential package, while the canonical algebra, finite-module, and
free-module structures are returned as local instances for the witness `R'`.  This prevents the
statement from manufacturing a globally chosen extension.

The universe `Type (max u v)` accommodates both the coefficient ring and the finite algebra
without imposing an artificial same-universe restriction.  The quotient relation is written as
an explicit `Ideal.span (Set.range ...)`, so downstream spectrum arguments can inspect the exact
family of split relations rather than unfold an opaque presentation predicate.

## Exact proof-unit manifest

`Algebra.exists_finiteFree_baseChange_surjective_splitPolynomialQuotient` is declared in
`ReasLib/RingTheory/Algebra/SplitPolynomialPresentation.lean` with body exactly `:= sorry`.
Construct a finite list of algebra generators, apply the finite-free root-adjunction API to the
required monic equations, tensor the successive extensions, and descend the evaluation map
through the displayed ideal.  The result is proposition-valued existential data, so the expected
`sorryAx` does not enter a standalone concrete definition.
