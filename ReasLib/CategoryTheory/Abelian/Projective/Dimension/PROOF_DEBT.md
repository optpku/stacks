# Proof Debt: Projective Dimension

| Owner | Declarations | Remaining proof work |
| --- | --- | --- |
| `Monotone` | `CategoryTheory.HasProjectiveDimensionLE.of_le` | Unfold the `LE` abbreviation to the strict bound and apply Mathlib's `hasProjectiveDimensionLT_of_ge` without requiring consumers to install a temporary local instance. |
| `Ext` | `CategoryTheory.HasProjectiveDimensionLE.iff_ext_eq_zero_of_ge`, `HasProjectiveDimensionLE.iff_ext_eq_zero_at_succ` | Rewrite the bound as `HasProjectiveDimensionLT X (n + 1)`; use Mathlib's Ext-vanishing characterization, and in the one-degree direction apply `hasProjectiveDimensionLT_of_enoughInjectives`. |
| `ShortExact` | `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLE_X₁`, `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLE_X₂`, `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLE_X₃` | In an arbitrary abelian category, rewrite `HasProjectiveDimensionLE X n` as `HasProjectiveDimensionLT X (n + 1)` and apply Mathlib's three canonical short-exact `LT` lemmas. |
