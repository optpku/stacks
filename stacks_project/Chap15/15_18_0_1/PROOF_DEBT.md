# 15.18.0.1 API rationale

This facade specializes the canonical closed-locus criterion to the extension of one base ideal and
has no local predicate or proof unit.

| Recalled API | Design reason |
|---|---|
| `Ideal.zeroLocus_subset_flatOverBaseLocus_iff` | The equivalence owns the passage from containment of `V(IS)` in the flat-over-base locus to primewise flatness of canonical localized modules; mapping `I` along `algebraMap` remains explicit source data. |
