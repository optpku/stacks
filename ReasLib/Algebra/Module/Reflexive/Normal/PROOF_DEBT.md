# Normal-domain reflexive modules: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.heightOneLocalizationIntersection` | 5/5 | Names the canonical infimum of the height-one localization images inside the generic localization.  It is an `abbrev`, so consumers retain the expected definitional reduction. | explicit data |
| `Module.IsReflexive.normalDomain_tfae` | 5/5 | Keeps the three standard normal-domain characterizations together and reuses the canonical torsion-free and `S2` predicates. | `:= sorry` |
| `Module.Dual.range_toTorsionQuotientGenericLocalization_eq_heightOneLocalizationIntersection` | 5/5 | States only equality of canonical submodules.  Its explicit `heval` and `hquot` inputs select the proof-parametric comparison map without hiding inverse construction in theorem debt. | `:= sorry` |
| `integralClosure.instIsReflexiveOfFinite` | 5/5 | Reflexivity of a finite integral closure is canonical downstream structure, so it is an instance; the fraction-field scalar tower is kept explicit in the typeclass context. | `:= sorry` |

The owner keeps Noetherianity and integral closedness only on the theorems that
use normal-domain intersection theory.  The intersection datum itself needs
only a domain and a module.  No height-one prime, embedding, or localization
inverse is chosen.

## Concrete-data audit

`#print axioms Module.heightOneLocalizationIntersection` reports no `sorryAx`.
The range theorem consumes
`Module.Dual.toTorsionQuotientGenericLocalizationOf`, whose proof-parametric
data constructor is also `sorryAx`-free.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/Reflexive/Normal.lean` have body exactly `:= sorry`:

1. `Module.IsReflexive.normalDomain_tfae`
2. `Module.Dual.range_toTorsionQuotientGenericLocalization_eq_heightOneLocalizationIntersection`
3. `integralClosure.instIsReflexiveOfFinite`
