# Proof Debt: Projective Grothendieck Rank

The non-Prop data in this leaf is explicit: `Projective.rankOne` and
`Finite.rankOne` are the classes of the bundled module `R`; the corresponding
`free` maps send an integer to its multiple of that class; and
`Projective.rankEquiv` uses `Projective.rank` and `Projective.free` as its two
functions. Deferred proofs occur only in the Grothendieck relation,
evaluation, and inverse-law fields.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.ModuleCat.K0.Projective.free_one` | Evaluate `zmultiplesHom` at `1`. |
| `CategoryTheory.ModuleCat.K0.Projective.relations_le_ker_rank` | Use finite-projective freeness over a local ring and additivity of finite rank on split short exact sequences. |
| `CategoryTheory.ModuleCat.K0.Projective.rank_of` | Apply the universal Grothendieck lift on a generator. |
| `CategoryTheory.ModuleCat.K0.Projective.rank_free` | Compute rank on integer multiples of the rank-one free class. |
| `CategoryTheory.ModuleCat.K0.Projective.free_rank` | Show every finite-projective generator has the class of a free module of its rank, then descend to `K₀(R)`. |
| `CategoryTheory.ModuleCat.K0.Projective.rankEquiv_apply` | Unfold the forward function of `rankEquiv`. |
| `CategoryTheory.ModuleCat.K0.Projective.rankEquiv_symm_apply` | Unfold the inverse function of `rankEquiv`. |
| `CategoryTheory.ModuleCat.K0.Finite.free_one` | Evaluate the finite-module `zmultiplesHom` at `1`. |

## Free-class API rationale

`Projective.rankOne/free` and `Finite.rankOne/free` live together in this
parent leaf because their construction requires only `[Ring R]`. The Domain
and PID leaves consume these maps but must not own them: doing so would add
irrelevant commutativity, domain, or principal-ideal assumptions to the
canonical virtual free classes. Both `rankOne` declarations expose the actual
class of `R`, and both `free` declarations are the explicit `zmultiplesHom`;
their `#print axioms` output is free of `sorryAx`.
