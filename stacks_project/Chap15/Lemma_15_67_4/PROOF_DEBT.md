# Lemma 15.67.4 integration

This facade is the one-sided flat-representative analogue of Lemma 15.67.3. Model choices remain
existential and there is no local proof debt.

| Recalled API | Design reason |
|---|---|
| `hasTorAmplitudeGE_iff_hasFlatRepresentativeGE.trans hasFlatRepresentativeGE_iff` | The typed composite gives the source's explicit lower-supported K-flat complex statement without inventing an upper endpoint. |
| `DerivedCategory.HasFlatRepresentativeGE` | A separate lower-bounded predicate records exactly the needed support condition and existential model boundary. |
| `DerivedCategory.hasFlatRepresentativeGE_iff` | The unpacking equivalence exposes the representative complex, isomorphism, K-flatness, and termwise flatness only to proofs that need them. |
| `DerivedCategory.HasTorAmplitudeGE.hasFlatRepresentativeGE` | The forward implication is independently convenient for constructing a resolution from one-sided Tor amplitude. |
| `DerivedCategory.HasFlatRepresentativeGE.hasTorAmplitudeGE` | The reverse implication turns a supplied model into the invariant property without unfolding the predicate. |
