# Weakly associated-prime API rationale

| API | Reuse | Design reason | Proof route |
|---|---:|---|---|
| `weaklyAssociatedPrimes.eq_empty_iff_subsingleton` | 5/5 | The set-valued owner belongs in the `weaklyAssociatedPrimes` namespace.  Equality with `∅` is placed first to follow the existing `associatedPrimes.eq_empty_iff_subsingleton` API and to consume an empty-set hypothesis without reversing an iff. | Combine `eq_empty_of_subsingleton` with `nonempty`; introduce `Nontrivial M` only in the contradiction direction. |
| `subsingleton_iff_weaklyAssociatedPrimes_eq_empty` | 3/5 | Chapter 10 keeps the textbook orientation and tag `0588`, but downstream library code should use the owner theorem above. | Reverse `weaklyAssociatedPrimes.eq_empty_iff_subsingleton`. |

The owner requires only `[CommRing R]`, an additive commutative group, and an `R`-module.  Neither
`Nontrivial M` nor `Subsingleton M` is an ambient instance because the theorem decides between
those alternatives.  This avoids proof-local instance pins in consumers.

## Statement-stage proof units

| Declaration | File | Body |
|---|---|---|
| `weaklyAssociatedPrimes.eq_empty_iff_subsingleton` | `ReasLib/RingTheory/Ideal/AssociatedPrime/Weak.lean` | `:= sorry` |
| `subsingleton_iff_weaklyAssociatedPrimes_eq_empty` | `stacks_project/Chap10/Lemma_10_66_5.lean` | `:= sorry` |
