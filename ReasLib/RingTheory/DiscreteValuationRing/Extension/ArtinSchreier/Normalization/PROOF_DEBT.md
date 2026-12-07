# Proof Debt: Integral Artin--Schreier Normalization

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `DVR.ArtinSchreier.Normalization.root_isIntegral_of_mem` | Exhibit the monic base Artin--Schreier polynomial annihilating the root. | `:= sorry` proposition |
| `DVR.ArtinSchreier.Normalization.adjoin_isIntegral_of_mem` | Extend root integrality to the singleton-generated subalgebra. | `:= sorry` proposition |
| `DVR.ArtinSchreier.Normalization.adjoin_etale_of_mem` | Use the monogenic quotient and the unit derivative `-1` to prove etaleness. | `:= sorry` proposition |
| `DVR.ArtinSchreier.Normalization.adjoin_isIntegralClosure_of_mem` | Combine integrality, normality from etaleness, and the fraction-field presentation from generation. | `:= sorry` proposition-valued class |
| `DVR.ArtinSchreier.Normalization.adjoin_branch_isUnramifiedAt_of_mem` | Apply the local consequences of etaleness at each maximal branch. | `:= sorry` proposition |
| `DVR.ArtinSchreier.Normalization.integralClosure_branch_isUnramifiedAt_of_mem` | Transport branchwise unramifiedness across the canonical integral-closure equivalence. | `:= sorry` proposition |

## Data audit

This leaf introduces no new carrier, root, quotient, localization, or chosen equivalence.  All six
declarations are proposition-valued facts about the explicit root and `Algebra.adjoin` supplied by
callers.  Any algebra equivalence used in the future proof is the canonical one furnished by
`IsIntegralClosure`, not a public `sorry`-backed datum.
