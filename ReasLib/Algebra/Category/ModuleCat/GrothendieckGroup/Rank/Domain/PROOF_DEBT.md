# Proof Debt: Generic Rank over a Domain

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `K0.Finite.genericRank_relations` | 5/5 | Isolates the only quotient well-definedness proof. The generator functional is the canonical `Module.finrank`; `Module.finrank_fractionRing_tensor` identifies it with fraction-field dimension. |
| `K0.Finite.genericRank` | 5/5 | Owns the canonical additive map `K'_0(R) →+ ℤ`; downstream code should not rebuild a `FreeAbelianGroup.lift` or its relation proof. |
| `K0.Finite.genericRank_of` | 5/5 | Gives the stable generator computation rule needed by every consumer without exposing the quotient implementation. |
| `K0.Finite.genericRank_free` | 4/5 | Separates the domain-valid right inverse from the PID-only left inverse, keeping the root API at its weakest assumptions. |
| `K0.Projective.genericRank` | 5/5 | Defines projective generic rank by the canonical comparison `K₀(R) →+ K'_0(R)`, so there is one generic-rank semantics rather than a second quotient lift. |
| `K0.Projective.genericRank_of` | 5/5 | Exposes the canonical `Module.finrank` computation on projective generators without a parallel object-level rank definition. |
| `K0.Projective.genericRank_free` | 4/5 | Records the domain-valid computation on virtual free projective classes and supplies the PID equivalence's right inverse. |
| `K0.Finite.genericRank_comp_projectiveToFinite` | 5/5 | Makes the dependency between the two rank maps explicit at map level, so comparison diagrams rewrite without pointwise extensionality glue. |

`Finite.rankOne` and `Finite.free` live in the parent `Rank.lean` beside the
projective versions because they require only `[Ring R]`. Putting them in this
domain leaf would attach an artificial domain assumption to canonical free
classes.

## Proof-unit manifest

Every theorem-like declaration introduced by this leaf has body `:= sorry`:

| Declaration | File |
|---|---|
| `CategoryTheory.ModuleCat.K0.Finite.genericRank_relations` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRank_of` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRank_free` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.genericRank_of` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.genericRank_free` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRank_comp_projectiveToFinite` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/Domain.lean` |

`Finite.genericRank` is explicit quotient-lift data and
`Projective.genericRank` is explicit map composition. Their `sorryAx`
dependency, if reported by `#print axioms`, comes only from the named
proposition-valued relation proof above.
