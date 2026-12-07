# Monic linear factors: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Polynomial.Monic.exists_eq_X_sub_C_mul_of_isRoot` | 5/5 | The root and monicity proofs are explicit inputs, while the complementary factor is genuinely noncanonical and therefore remains under `Exists`.  The equation is oriented with the linear factor on the left, matching monic division and downstream rewriting. | `:= sorry` |
| `Polynomial.Monic.exists_finiteFree_extension_with_monic_linearFactor` | 5/5 | The extension ring, root, and factor are source-level existence data, so the API does not install a choice-valued construction or global instances.  Finite freeness is exposed through the shared map predicate `RingHom.FiniteFree`, rather than as two unrelated proof fields. | `:= sorry` |

Both declarations use only a commutative coefficient ring.  No domain, field, Noetherian, or
local hypothesis is needed.  The extension stays in `Type u` because the canonical witness is
`AdjoinRoot p`, which lives in the coefficient ring's universe.  All algebra and ring instances
for the existential extension are scoped inside the returned witness; none is installed globally.

## Exact proof-unit manifest

Both declarations are in `ReasLib/RingTheory/Polynomial/LinearFactor.lean` and have bodies
exactly `:= sorry`.

1. `Polynomial.Monic.exists_eq_X_sub_C_mul_of_isRoot`.

   Use monic division by `X - C a`, the root criterion for zero remainder, and monicity of the
   complementary factor.

2. `Polynomial.Monic.exists_finiteFree_extension_with_monic_linearFactor`.

   Use the canonical `AdjoinRoot p` algebra, its finite/free instances for monic `p`, and the
   root-factor theorem above.  Package the two module properties with
   `RingHom.finiteFree_algebraMap`.

Both results are propositions, so their expected `sorryAx` does not select reusable concrete
data.  The leaf introduces no data declaration.
