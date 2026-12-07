# Proof debt: finite presentation over a pre-valuation ring

This manifest tracks the existential classification theorem deferred in
`ReasLib.Algebra.Module.FinitePresentation.PreValuationRing`.

| Declaration | Proof route | Status |
|---|---|---|
| `Module.FinitePresentation.exists_linearEquiv_directSum_principalQuotients_of_preValuationRing` | Induct on residue-space dimension, split a principal-pure cyclic span via 0ASM, and combine it with the decomposition of the quotient. | `:= sorry` |

The finite family and linear equivalence are genuinely noncanonical source
witnesses, so they remain under `∃`/`Nonempty`; no public choice is made.
