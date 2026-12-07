# Proof Debt: Trivial Finite Free Sums

The generic generator family and its `ObjectProperty.additiveClosure` contain
no deferred data. Every deferred declaration below is proposition-valued.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ChainComplex/TrivialSum` | `ChainComplex.trivialSums.single`, `.disk`, `.coproduct`, `.biprod`, `.of_isZero` | Package the two generic generators into `ObjectProperty.ofObj`, then use finite-coproduct closure. The isomorphism API is already discharged by the canonical `ObjectProperty` instance. |
| `FiniteFree/TrivialSum/LocalRing` | `FiniteFreeComplex.isTrivialSum_of_exact_of_depth_zero` | Induct on the total positive rank, split a unit differential entry as an identity disk, and use a nonzero element annihilated by the maximal ideal at depth zero. |
| `FiniteFree/TrivialSum/LocalRing` | `FiniteFreeComplex.isTrivialSum_of_exact_of_artinian` | Apply the same disk-splitting induction in the Artinian local case, including the field endpoint. |
| `FiniteFree/TrivialSum/Rank` | `FiniteFreeComplex.IsTrivialSum.exteriorRank_diffAt`, `.rankMinorIdeal_diffAt` | Induct through the additive closure; compute the generator cases and transport exterior rank and maximal-minor ideals across isomorphisms and finite coproducts. The adjacent-rank theorem is then a short corollary of the reusable alternating-tail recurrence. |
