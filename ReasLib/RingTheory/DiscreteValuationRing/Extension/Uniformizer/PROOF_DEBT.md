# Proof Debt: Prescribed Uniformizers

This leaf owns the explicit uniformizer data and the existence theorem used by tag `09EW`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `DVR.UniformizerCongruence.spec` | Assemble the four conjuncts from the corresponding structure law fields. | `:= sorry` proposition |
| `DVR.UniformizerCongruence.nonempty_iff` | Convert between the explicit structure and its three witnesses together with the four defining laws. | `:= sorry` proposition |
| `DVR.Field.exists_totallyRamified_with_uniformizer` | Treat degree one by the trivial extension, mixed characteristic by the Eisenstein root extension `X ^ q - π`, and equal characteristic by the separable additive polynomial `X ^ q - π ^ (n + q - 1) * X - π`; then identify the root-ring fraction field and normalization and transport the uniformizer equations. | `:= sorry` existence proposition |

## Data audit

`DVR.UniformizerCongruence` explicitly stores the target uniformizer, both correction coefficients,
and four proposition-valued laws.  It has no `sorry`-backed carrier, map, or witness.  The main
theorem is genuinely existential in the source: no global extension or preferred uniformizer is
selected.  Consequently the three deferred units above affect only proposition-valued output.

`#print axioms DVR.UniformizerCongruence` audits the concrete structure owner independently of the
existence theorem.
