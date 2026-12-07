# Flat positive inverse limits: API design and proof debt

This leaf owns the two reusable consequences of a surjective positive inverse
system whose stages are flat over the corresponding ideal-power quotients.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `CategoryTheory.PNatInverseSystem.tensorLimitComparison_bijective` | 5/5 | Separates the finite-test-module comparison isomorphism from the final flatness corollary.  It exposes bijectivity of the canonical `limit.post` map rather than selecting an inverse equivalence. | `:= sorry`. |
| `CategoryTheory.PNatInverseSystem.limit_flat` | 5/5 | Packages the stagewise quotient-flat and surjective-transition hypotheses into the flatness property consumers need for the inverse limit. | `:= sorry`. |

The quotient-module and scalar-tower structures at every positive stage are
typeclass families because they determine how the displayed terms elaborate.
Stagewise flatness and transition surjectivity stay explicit: they are
noncanonical facts about the chosen system and must not be inferred globally.
The finite test module `Q` is explicit, with its finiteness as canonical
structure.  Its universe matches `ModuleCat A`, reflecting the categorical
owner rather than imposing an extra theorem hypothesis.

## Exact proof-unit manifest

The following declarations in
`ReasLib/CategoryTheory/InverseSystem/Positive/Flat.lean` have bodies exactly
`:= sorry`:

1. `CategoryTheory.PNatInverseSystem.tensorLimitComparison_bijective`
2. `CategoryTheory.PNatInverseSystem.limit_flat`

This leaf introduces no non-Prop data.
