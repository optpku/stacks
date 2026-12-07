# Proof Debt: Kummer--Artin--Schreier Generators

This manifest covers the field-theoretic generator API for tag `09F3`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.IsQuotient.isAlgebraic_of_generator` | Use the normalized quotient shape to build a monic degree-`p` equation over the intermediate field and evaluate it at the root. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.finiteDimensional_of_generator` | Combine algebraicity of the root with finite-dimensionality of a simple integral adjunction and the generation equality. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.RootPresentation.finiteDimensional` | Apply the quotient-generator theorem to the fields stored by the root presentation. | `:= sorry` proposition-valued class |

## Assumption audit

The `[Fact p.Prime]` parameter is mathematically necessary.  Without it the normalized shape can
degenerate at `p = 1` to the zero polynomial and does not force an arbitrary chosen generator to be
algebraic.  All source consumers already work at a prime `p`.

## Data audit

This leaf introduces no carrier, polynomial, root, or map.  Its three deferred declarations are
proposition-valued consequences of the explicit `IsQuotient` and `RootPresentation` data.

