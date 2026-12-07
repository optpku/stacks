# API Rationale: Lemma 15.107.7

| Recalled API | Design reason |
|---|---|
| `typed specialization of BranchNumber.eq_top_of_infinite_minimalPrimes` | Infinite minimal-prime set forces the branch number to the extended-natural top value. |
| `typed specialization of GeometricBranchNumber.eq_top_of_infinite_minimalPrimes` | The geometric companion records the same infinite behavior after strict Henselization. |
| `typed specialization of BranchNumber.eq_one_iff_isUnibranch` | One branch is identified exactly with the intrinsic unibranch predicate. |
| `typed specialization of GeometricBranchNumber.eq_one_iff_isGeometricallyUnibranch` | One geometric branch is identified with geometric unibranchness. |
| `typed specialization of BranchNumber.eq_card_normalization` | Under finite minimal primes, branches are counted by maximal ideals of the normalization. |
| `typed specialization of GeometricBranchNumber.eq_card_normalization` | Geometric branches count normalization points together with residue-field embedding types. |

Extended naturals uniformly cover finite and infinite cases.  Henselization objects remain explicit in
the numeric definitions, while equivalences with unibranch predicates prove the intrinsic meaning.
Finite-cardinality formulas expose the normalization geometry without selecting enumerations.
