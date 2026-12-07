# API Rationale: Lemma 15.111.10

| Recalled API | Design reason |
|---|---|
| `typed specialization of integralClosure.exists_smul_eq_of_under_eq` | The source check gives transitivity of the profinite Galois action on primes above a fixed base prime. |
| `typed specialization of integralClosure.ResidueField.normal` | The residue extension is normal for a possibly infinite Galois extension. |
| `typed specialization of integralClosure.ResidueField.stabilizerHom_surjective` | The profinite decomposition group surjects onto residue-field automorphisms. |
| `integralClosure.exists_smul_eq_of_under_eq` | The generic prime-transitivity theorem depends only on equal contraction and returns a noncanonical Galois element existentially. |
| `integralClosure.ResidueField.normal` | The infinite-Galois residue normality theorem is distinct from the finite-group invariant API. |
| `Ideal.ResidueField.Invariant.stabilizerHom` | The canonical stabilizer action map is reused as the target of the profinite theorem. |
| `integralClosure.ResidueField.stabilizerHom_surjective` | Surjectivity is stated on that canonical map without choosing automorphism lifts. |

The APIs use `Gal(L/K)` directly and do not force a finite-group specialization.  Lying-over data
determines the residue algebra locally; prime movers and automorphism lifts remain existential.
