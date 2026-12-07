# Regular and H1-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsRegularIdeal` | Uses the existing local predicate `IsGeneratedByRegularSequence` on a principal-open neighborhood of every containing prime. |
| `Ideal.isRegularIdeal_iff` | Gives the finite-family form needed to compare regularity with Koszul regularity. |
| `Ideal.IsH1RegularIdeal` | Defines the degree-one condition through the shared finite-away-generation owner and `IsH1RegularSequence`. |
| `Ideal.isH1RegularIdeal_iff` | Exposes its concrete principal-open finite-family criterion. |
| `Ideal.IsRegularIdeal.isKoszulRegular` | Records the first implication in the ideal regularity hierarchy without forcing consumers through generator witnesses. |
| `Ideal.IsRegularIdeal.fg` | Provides finite generation directly at the strongest ideal level. |
| `Ideal.IsKoszulRegularIdeal.isH1Regular` | Records the homological weakening from all positive degrees to degree one. |
| `Ideal.IsH1RegularIdeal.fg` | Makes finite generation available before passing to quasi-regularity. |

The hierarchy is split into atomic implications so downstream files import and
apply only the regularity strength they need. All declarations are Prop-valued;
the locally chosen finite generators remain existential source data.

## Exact proof-unit manifest

The following six declarations in
`ReasLib/RingTheory/Ideal/Regularity.lean` have bodies exactly `:= sorry`:

1. `Ideal.isRegularIdeal_iff`
2. `Ideal.isH1RegularIdeal_iff`
3. `Ideal.IsRegularIdeal.isKoszulRegular`
4. `Ideal.IsRegularIdeal.fg`
5. `Ideal.IsKoszulRegularIdeal.isH1Regular`
6. `Ideal.IsH1RegularIdeal.fg`
