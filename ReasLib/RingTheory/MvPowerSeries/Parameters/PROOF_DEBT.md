# Power-series parameters: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `MvPowerSeries.constantCoeff_eq_zero_of_mem_maximalIdeal` | Converts maximal-ideal membership into the exact zero-constant-term premise needed by substitution. |
| `MvPowerSeries.regularParameterSubst` | Owns the canonical substitution map determined by a parameter family. |
| `MvPowerSeries.regularParameterSubst_X` | Gives the generator-level computation rule for rewriting through that map. |
| `MvPowerSeries.regularParameterSubst_bijective` | Separates the regular-parameter criterion from construction of the substitution map. |
| `MvPowerSeries.exists_quotientAlgEquiv_of_isPartOfRegularSystemOfParameters` | Returns complementary coordinates and the quotient equivalence together, including their generator specification. |
| `MvPowerSeries.cohenResidueCharacteristic_mem_maximalIdeal` | Supplies the membership proof required to package the residue characteristic as a parameter. |
| `MvPowerSeries.cohenResidueCharacteristicParameter` | Defines that distinguished parameter as the literal coefficient-ring image with its subtype proof. |
| `MvPowerSeries.hasEval_of_mem_maximalIdeal` | Isolates convergence of finite maximal-ideal-valued families from the evaluation map itself. |
| `MvPowerSeries.cohenParameterEval` | Owns the canonical continuous evaluation map over a Cohen ring. |
| `MvPowerSeries.cohenParameterEval_X` | Gives its coordinate-variable computation rule. |
| `MvPowerSeries.cohenParameterEval_bijective` | States bijectivity under the residue-characteristic regular-parameter criterion. |
| `MvPowerSeries.cohenPartialParameters_length_le` | Exposes the numerical bound separately so consumers need not unpack the quotient equivalence. |
| `MvPowerSeries.exists_cohenQuotientAlgEquiv_of_isPartOfRegularSystemOfParameters` | Packages complementary parameters, the Cohen-ring quotient equivalence, and its coordinate law. |

The field and Cohen-ring constructions are separate because ordinary
substitution over a field needs only zero constant coefficients, whereas the
Cohen-ring map uses convergent evaluation for the maximal-ideal-adic topology.
The finite coordinate types are `Fin n` because the length bounds and
complementary family use arithmetic on `n` and `r`.

`regularParameterSubst`, `cohenResidueCharacteristicParameter`, and
`cohenParameterEval` are concrete data. They are canonical expressions in the
input family: respectively `substAlgHom`, the literal algebra-map image, and
`MvPowerSeries.aeval`. Their current `sorryAx` dependency enters only through
Prop-valued premises (zero constant coefficient, maximal-ideal membership, and
convergence). No theorem placeholder supplies a polynomial, coordinate family,
or algebra homomorphism as witness data.

The adic topology, uniformity, `WithIdeal`, completeness, and separation
instances used to construct Cohen-ring evaluation are deliberately local.
They pin one coherent proof environment without adding topology instances to
the public API or risking ambient instance diamonds.

## Exact proof-unit manifest

The following fourteen declarations in
`ReasLib/RingTheory/MvPowerSeries/Parameters.lean` have bodies exactly
`:= sorry`:

1. `MvPowerSeries.constantCoeff_eq_zero_of_mem_maximalIdeal`
2. `MvPowerSeries.regularParameterSubst_X`
3. `MvPowerSeries.regularParameterSubst_bijective`
4. `MvPowerSeries.exists_quotientAlgEquiv_of_isPartOfRegularSystemOfParameters`
5. `MvPowerSeries.cohenResidueCharacteristic_mem_maximalIdeal`
6. `MvPowerSeries.cohenAdicIsUniformAddGroup`
7. `MvPowerSeries.cohenAdicIsTopologicalRing`
8. `MvPowerSeries.cohenAdicCompleteSpace`
9. `MvPowerSeries.cohenAdicT2Space`
10. `MvPowerSeries.hasEval_of_mem_maximalIdeal`
11. `MvPowerSeries.cohenParameterEval_X`
12. `MvPowerSeries.cohenParameterEval_bijective`
13. `MvPowerSeries.cohenPartialParameters_length_le`
14. `MvPowerSeries.exists_cohenQuotientAlgEquiv_of_isPartOfRegularSystemOfParameters`

Items 6--9 are local Prop-valued instance proofs, not exported instances. The
three public data definitions contain no direct `sorry` body.
