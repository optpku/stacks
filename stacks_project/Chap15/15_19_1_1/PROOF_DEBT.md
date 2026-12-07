# Condition 15.19.1.1 API rationale

The local notation names exactly the source ideal `I'.map (algebraMap R' S') + J'`; no predicate,
instance, or proof unit is added.

| Recalled API | Design reason |
|---|---|
| `Ideal.zeroLocus_subset_flatOverBaseLocus_iff K'` | The equivalence is the reusable bridge between the closed-subset inclusion and primewise flatness of canonical localizations. |
| `zeroLocus K' ⊆ Module.flatOverBaseLocus R' S' M'` | The proposition-only locus view records the source condition itself for downstream signatures without introducing an alias. |
