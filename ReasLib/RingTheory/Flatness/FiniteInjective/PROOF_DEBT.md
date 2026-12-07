# Finite injective descent: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.Flat.of_finite_injective_baseChange` | 5/5 | The conclusion namespace records the property being descended.  Injectivity and flatness of the selected scalar extension are explicit propositions, while ring/module structures and finite scalar extension are canonical instances. | `:= sorry` |
| `Module.Projective.of_finite_injective_baseChange` | 5/5 | The projective companion has the same map boundary as the flat theorem, allowing callers to change only the descended property.  The base-changed projectivity witness remains explicit to avoid a temporary global instance. | `:= sorry` |

Both declarations require the source ring to be Noetherian and the algebra to be module-finite;
they do not separately require the target ring to be Noetherian because that fact follows from the
finite algebra when needed in the proof.  Neither declaration assumes `M` finite: the input
property of `S tensor[R] M` is the actual descent datum.  The algebra-map injectivity proof is kept
as an ordinary argument because injectivity is a property of the selected map, not typeclass data.

The tensor product is written in the scalar-first orientation used by `LinearMap.baseChange`, so
the API does not expose a commutation equivalence or a local tensor-product instance.

## Exact proof-unit manifest

Both declarations are in `ReasLib/RingTheory/Flatness/FiniteInjective.lean` and have bodies
exactly `:= sorry`.

1. `Module.Flat.of_finite_injective_baseChange`.
2. `Module.Projective.of_finite_injective_baseChange`.

Use finite injective descent over the Noetherian source; derive the projective clause from the
corresponding finite-presentation and flatness criteria.  Both declarations are propositions and
introduce no concrete data definition.
