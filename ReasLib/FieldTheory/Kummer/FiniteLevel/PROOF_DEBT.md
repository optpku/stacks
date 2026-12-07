# Proof Debt: Kummer--Artin--Schreier Finite Levels

This manifest covers the finite-level data and proposition API for tags `09F4` and `09F5`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.RootEquation.IsFiniteLevel.spec` | Unfold the uniformizer-free source predicate. | `:= sorry` existence proposition |
| `KummerArtinSchreier.RootPresentation.IsFiniteLevel.spec` | Delegate to the underlying root-equation specification. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.IsNormalized.isUnit` | Eliminate the zero-denominator branch using positivity. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.denominator_eq` | Project the denominator field of the equation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.eval_eq_denominator` | Rewrite the stored root equation by the denominator field. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.canonical_eval_eq_denominator` | Rewrite by the canonical-polynomial equality and use the denominator evaluation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.irreducible` | Project irreducibility from the finite-level condition. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.n_lt` | Project the strict exponent bound from the finite-level condition. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.root_isFiniteLevel` | Convert the associated uniformizer powers and strict exponent bound into a maximal-ideal witness for the source predicate. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.isExtension` | Package the root, canonicity, source finite-level witness, and degree into `IsExtension`. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.quotient` | Project the quotient condition from the underlying root equation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.canonical_quotient` | Rewrite the projected quotient condition by canonicity. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Equation.finiteDimensional` | Apply prime-degree finite-dimensionality of the underlying root presentation. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.FiniteLevel.Presentation.isFiniteLevel` | Project the presentation's finite-level field. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.isNormalized` | Factor a nonunit numerator by the DVR uniformizer and contradict minimality with a smaller level. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.isExtension` | Apply the equation-level packaging theorem to the presentation fields. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.isAtLevel` | Choose the presentation itself in `IsAtLevel`. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.quotient` | Delegate to the underlying equation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.canonical_quotient` | Delegate to the canonical underlying equation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.level_le` | Apply the stored minimality field. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.level_eq` | Apply minimality in both directions and use antisymmetry. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.level_nonneg` | Use nonnegativity of the numerator and positivity of the denominator in `n / e`. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.level_lt` | Convert `n < p * e` to the rational inequality using `e > 0`. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.Presentation.finiteDimensional` | Delegate to the prime-degree underlying equation. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.FiniteLevel.IsExtension.root_canonical` | Project the first component of the chosen root specification. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.root_isFiniteLevel` | Project the second component of the chosen root specification. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.exists_root` | Re-expose the existential defining `IsExtension`. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.exists_equation` | Choose DVR valuation coordinates for the source maximal-ideal witness and package a canonical denominator equation. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.finrank_eq` | Project the degree component of the chosen root specification. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.finiteDimensional` | Apply finite-dimensionality of the chosen prime-degree root presentation. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.FiniteLevel.IsExtension.exists_level` | Normalize a denominator equation and minimize its discrete rational valuation ratio. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsExtension.congr` | Transport the root presentation and all source conditions across compatible ring equivalences. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.presentation_level` | Project the specification of the chosen minimal presentation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.exists_presentation` | Re-expose the existential defining `IsAtLevel`. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.toExtension` | Forget the exact level through the chosen presentation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.finrank_eq` | Project the degree of the chosen presentation. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.finiteDimensional` | Delegate to finite-dimensionality of the chosen presentation. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.nonneg` | Rewrite the exact level and apply presentation-level nonnegativity. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.lt_prime` | Rewrite the exact level and apply the presentation's strict prime bound. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.unique` | Rewrite both levels by chosen presentations and use minimal-level uniqueness. | `:= sorry` proposition |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.congr` | Transport a minimal presentation across compatible equivalences and preserve its rational coordinates. | `:= sorry` proposition |

## Assumption audit

`Equation.finiteDimensional` and `Presentation.finiteDimensional` explicitly require
`[Fact p.Prime]`.  Without primality, the normalized quotient shape can degenerate at `p = 1` and
does not force the chosen root to be algebraic.  The extension-level and exact-level APIs already
carry this source assumption.

## Data audit

`Equation` explicitly stores its root presentation, denominator parameter, exponents, numerator,
association proof, and denominator equality.  `Presentation` extends it only with proposition-valued
finite-level, canonicity, degree, and minimality fields.  `IsExtension.root` and
`IsAtLevel.presentation` are the two noncomputable accessors selected from genuine existential
properties; their canonical projection/specification API is provided by `root_canonical`,
`root_isFiniteLevel`, `finrank_eq`, `presentation_level`, and the corresponding `exists_*` theorems.
Downstream code should use those specifications, not unfold `Classical.choose`.  The bottom-of-file
`#print axioms` commands audit all concrete and choice-based owners.

