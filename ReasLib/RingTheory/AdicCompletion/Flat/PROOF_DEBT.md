# Flat adic completions: API design and proof debt

This leaf owns the module-flatness half of the quotient-and-Tor criterion for
adic completion.  Noetherianity of the completed ring remains in its separate
owner.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `AdicCompletion.module_flat_of_quotient_flat_of_isZero_tor_one` | 5/5 | States the criterion directly in terms of the quotient module and categorical `Tor_1`.  It keeps finite generation, quotient flatness, and Tor vanishing as distinct hypotheses, making each prerequisite independently reusable and diagnosable. | `:= sorry`. |

`I.FG`, quotient flatness, and the `IsZero` witness are explicit propositions:
none is a canonical instance for arbitrary `I` and `M`.  Noetherianity of
`R / I` remains a typeclass because it is ambient ring structure.  The module
carrier shares the ring universe because the theorem uses the selected
`ModuleCat R` Tor owner; this is a categorical universe boundary, not an
additional algebraic assumption.

The theorem concludes `Module.Flat` over `AdicCompletion I R` directly and
does not bundle a new module structure or a chosen resolution.  The companion
`AdicCompletion.isNoetherianRing` is imported from its own owner rather than
redeclared here.

## Exact proof-unit manifest

The following declaration in
`ReasLib/RingTheory/AdicCompletion/Flat.lean` has body exactly `:= sorry`:

1. `AdicCompletion.module_flat_of_quotient_flat_of_isZero_tor_one`

This leaf introduces no non-Prop data.
