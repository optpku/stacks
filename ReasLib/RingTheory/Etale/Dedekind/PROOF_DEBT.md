# Etale algebras over Dedekind domains: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Etale.exists_finiteProductOfDedekindDomains` | States the global finite-product decomposition while keeping the index type, factor rings, instances, and equivalence under existential/`Nonempty` Prop packaging. |
| `Algebra.Etale.localizationAtMaximal_isField_of_under_eq_bot` | Isolates the zero-contraction branch forced by Mathlib's convention that fields are Dedekind domains. |
| `Algebra.Etale.localizationAtMaximal_isDVR_of_under_ne_bot` | Isolates the nonzero-contraction branch and existentially packages the local domain instance. |
| `Algebra.Etale.localizationAtMaximal_isField_orDVR` | Gives consumers the complete local alternative without requiring them to split on contraction. |

The global decomposition is a proposition, not selected product data, so its
statement-stage proof does not create a `sorryAx`-derived equivalence. The DVR
branch cannot absorb the field branch because `IsDiscreteValuationRing` excludes
fields in Mathlib. The maximal point determines its prime localization and
needs no separate primality argument.

## Exact proof-unit manifest

The following four declarations in `ReasLib/RingTheory/Etale/Dedekind.lean`
have bodies exactly `:= sorry`:

1. `Algebra.Etale.exists_finiteProductOfDedekindDomains`
2. `Algebra.Etale.localizationAtMaximal_isField_of_under_eq_bot`
3. `Algebra.Etale.localizationAtMaximal_isDVR_of_under_ne_bot`
4. `Algebra.Etale.localizationAtMaximal_isField_orDVR`
