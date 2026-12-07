# Proof Debt: Truncation Splitting Specializations

The specialization below is proposition-valued and chooses no decomposition isomorphism: the
source conclusion deliberately records only its existence through `Nonempty`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/TruncationSplitting/GlobalDimension` | `DerivedCategory.ShiftedCohomology.Split.ofGlobalDimensionLEOne` | Apply `Split.ofExtTwo` using the uniform degree-two Ext consequence of `HasGlobalDimensionLE R 1`, resolving the module Ext model inside the owner leaf. |
| `DerivedCategory/TruncationSplitting/Dedekind` | `DerivedCategory.ShiftedCohomology.Split.ofDedekindDomain` | Specialize `Split.ofGlobalDimensionLEOne` using the canonical Dedekind-domain global-dimension instance. |

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `ShiftedCohomology.Split.ofGlobalDimensionLEOne` | 5/5 | Hides module Ext-model and universe plumbing behind the canonical ring-level class; the conclusion keeps the finite interval and decomposition isomorphism existential. |
| `ShiftedCohomology.Split.ofDedekindDomain` | 5/5 | Thin specialization through the canonical Dedekind global-dimension instance, with no repeated ideal or Ext proof in consumers. |

Both theorem bodies are intentionally exact `:= sorry` at statement stage.  Their conclusions use
`Nonempty` for the isomorphism, so neither theorem installs a selected decomposition as data.
