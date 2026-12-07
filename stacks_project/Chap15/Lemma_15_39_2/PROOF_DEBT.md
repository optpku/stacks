# Lemma 15.39.2 API rationale

This chapter file is a tagged recall of the power-series parameter API and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `MvPowerSeries.regularParameterSubst` | Exposes the canonical substitution homomorphism determined by a regular parameter family as concrete data. |
| `MvPowerSeries.regularParameterSubst_X` | Gives the generator computation rule needed to identify the substitution without unfolding convergence machinery. |
| `MvPowerSeries.regularParameterSubst_bijective` | States the isomorphism property as bijectivity of the named map, avoiding inverse data selected from a deferred theorem. |
| `IsLocalRing.IsPartOfRegularSystemOfParameters.length_le` | Reuses the general local-ring length bound instead of creating a power-series-specific numerical lemma. |
| `MvPowerSeries.exists_quotientAlgEquiv_of_isPartOfRegularSystemOfParameters` | Keeps the complementary-coordinate choice and quotient equivalence existential, since neither is canonical. |
| `MvPowerSeries.cohenResidueCharacteristicParameter` | Names the distinguished mixed-characteristic parameter separately from the following evaluation map. |
| `MvPowerSeries.cohenParameterEval` | Exposes the continuous Cohen-parameter evaluation homomorphism as stable concrete data. |
| `MvPowerSeries.cohenParameterEval_X` | Records its value on each variable without exposing the owner's topology and convergence implementation. |
| `MvPowerSeries.cohenParameterEval_bijective` | Keeps the mixed-characteristic isomorphism assertion Prop-valued on the already named map. |
| `MvPowerSeries.cohenPartialParameters_length_le` | Isolates the mixed-characteristic length bound for callers that do not need a quotient presentation. |
| `MvPowerSeries.exists_cohenQuotientAlgEquiv_of_isPartOfRegularSystemOfParameters` | Returns the complementary power-series quotient model existentially, retaining the parameter choice rather than installing it globally. |

Field and Cohen-ring constructions remain distinct because their convergence inputs differ. The
chapter recreates no substitution map, inverse, complementary coordinates, or topology.
