# Lemma 15.11.5 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/IntegralClosure/QuotientDecomposition.lean` and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `integralClosure.quotientMap` | Makes the canonical reduction comparison directly composable as an `(A / I)`-algebra homomorphism. The chapter should not rebuild quotient algebra structures or choose a second map. |
| `exists_integralClosure_product_decomposition_mod_ideal_with_localization` | Preserves the full `09XH` compatibility package in one owner theorem; splitting its witnesses across chapter-local helpers would lose the equations tying the decomposition to the away localization. |

The source block retains the textbook tag and imports the owner directly. It introduces no
compatibility aliases because repository consumers can use the namespace-qualified owner names,
and it introduces no local notation or local instances.
