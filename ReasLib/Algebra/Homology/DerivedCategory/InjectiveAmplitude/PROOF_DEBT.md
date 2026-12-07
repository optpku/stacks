# Module injective amplitude

This layer owns module-category compatibility names and the module-specific Ext test families.
The abstract invariant remains in `CategoryTheory.DerivedCategory`; Noetherian and local
hypotheses appear only in the leaves where they are mathematically required.

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `CategoryTheory.HasInjectiveAmplitudeIn` | 5/5 | Historical module spelling as a definitional abbreviation of the abstract property. |
| `CategoryTheory.HasFiniteInjectiveDimension` | 5/5 | Historical module spelling of the abstract finite-interval property. |
| `hasInjectiveAmplitudeIn_iff_exists_representative` | 5/5 | Keeps the raw module-complex formulation needed by explicit calculations. |
| `hasFiniteInjectiveDimension_iff` | 5/5 | Exposes finite dimension as existence of an integer amplitude interval. |
| `InjectiveAmplitude.iff_idealQuotient_ext_subsingleton` | 5/5 | Reduces all module tests to the cyclic family `R/I`; this reduction is module-specific and therefore does not pollute the abstract owner. |
| `InjectiveAmplitude.ext_tfae` | 5/5 | Keeps amplitude, all-module Ext vanishing, and ideal-quotient Ext vanishing in one source-faithful TFAE so degrees and endpoints cannot drift. |
| `HasFiniteInjectiveDimension.iff_eventually_idealQuotient_ext` | 5/5 | Noetherian devissage with a visible Jacobson-radical ideal; `DerivedCategory.Plus` carries exactly the lower bound. |
| `HasFiniteInjectiveDimension.iff_eventually_residueField_ext` | 5/5 | Local specialization collapses the ideal-quotient family to the canonical residue field. |

The Noetherian theorem requires finite cohomology explicitly degree by degree; that evidence is not
canonical ambient structure.  The local theorem uses the canonical `IsLocalRing.ResidueField`, so
no residue-field choice enters its public API.

## Proof-unit manifest

The two compatibility abbreviations are explicit and debt-free.  The following exact
statement-stage proof units are all proposition-valued:

- `CategoryTheory.hasInjectiveAmplitudeIn_iff_exists_representative`
- `CategoryTheory.hasFiniteInjectiveDimension_iff`
- `CategoryTheory.DerivedCategory.InjectiveAmplitude.iff_idealQuotient_ext_subsingleton`
- `CategoryTheory.DerivedCategory.InjectiveAmplitude.ext_tfae`
- `CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension.iff_eventually_idealQuotient_ext`
- `CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension.iff_eventually_residueField_ext`

They live in the root, `Ext`, `Noetherian`, and `Local` files under this directory.
