# Proof Debt: Prime Noether Normalization

The concrete owner is `MvPolynomial.NoetherNormalization.tailIdeal`; it is a
deterministic span and does not hide data behind an existential.  The theorem
below records the reusable coordinate-normal-form result for prime ideals.

| Proof unit | Required mathematical content |
|---|---|
| `MvPolynomial.NoetherNormalization.tailIdeal_def` | Unfold the canonical tail-coordinate span. |
| `MvPolynomial.NoetherNormalization.X_mem_tailIdeal` | Put each selected coordinate generator into the defining span. |
| `MvPolynomial.NoetherNormalization.tailIdeal_mono` | Use inclusion of the generating sets when the cutoff increases. |
| `MvPolynomial.NoetherNormalization.tailIdeal_eq_bot_of_le` | Show the generating set is empty when `n ≤ r`. |
| `MvPolynomial.NoetherNormalization.exists_finite_comap_eq_tailIdeal` | Noether normalization with a finite coordinate change and contraction equal to the tail ideal indexed by `Cardinal.toNat (Algebra.trdeg k q.ResidueField)`. |

