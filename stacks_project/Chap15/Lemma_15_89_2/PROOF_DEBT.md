# API Rationale: Lemma 15.89.2

| Recalled API | Design reason |
|---|---|
| `ChainComplex.IdealPowerResolution.exists_resolution` | Existential infinite resolution by direct sums of positive ideal-power quotients. |
| `ChainComplex.IdealPowerResolution.IsTermwiseQuotientSum` | Prop-valued termwise shape predicate, reusable independently of exactness. |
| `ModuleCat.IdealPower.Cover.π` | Explicit canonical quotient-cover morphism used to build each resolution step. |

The cover map is concrete data.  Resolution existence remains a proposition and does not install a
chosen complex or direct-sum decomposition globally.
