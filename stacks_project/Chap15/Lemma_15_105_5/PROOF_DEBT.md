# API Rationale: Lemma 15.105.5

| Recalled API | Design reason |
|---|---|
| `IsAbsolutelyFlatRing.tfae` | The four-way theorem packages the textbook characterizations for proofs that naturally proceed by TFAE chaining. |
| `IsAbsolutelyFlatRing.iff_hasWeakDimensionLE_zero` | The atomic equivalence connects absolute flatness directly to homological weak dimension zero. |
| `IsAbsolutelyFlatRing.iff_isReduced_and_krullDimLE_zero` | The dimension-theoretic characterization keeps reducedness and Krull dimension as canonical predicates. |
| `IsAbsolutelyFlatRing.iff_forall_isField_localizationAtPrime` | The local characterization states precisely that every prime localization is a field. |
| `IsAbsolutelyFlatRing.isReduced` | The projection supplies reducedness without requiring callers to destruct the dimension equivalence. |
| `IsAbsolutelyFlatRing.krullDimLE_zero` | The companion projection exposes the Krull-dimension bound independently. |

Atomic equivalences and projections coexist with `TFAE`: the former are better rewrite rules, while
the latter mirrors the source's four-condition proof.  All conclusions use existing canonical
classes and predicates.
