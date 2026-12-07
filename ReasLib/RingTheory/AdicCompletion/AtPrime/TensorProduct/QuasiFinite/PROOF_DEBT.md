# Quasi-finite completed splitting proof debt

This leaf states the product splitting of a completed base change at a
quasi-finite prime.  It deliberately returns an existential package because
the complementary factor is genuinely noncanonical in the source theorem.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.AtPrime.TensorProduct.exists_prodAlgEquiv_of_quasiFiniteAt` | 5/5 | The theorem exposes a complementary ring `B`, its canonical structure needed by the equivalence, and an algebra equivalence whose first projection is exactly `TensorProduct.map q (AlgHom.id R S)`.  The projection specification preserves the usable canonical component instead of returning an unstructured product decomposition. |

`Algebra.FiniteType R S`, `IsNoetherianRing R`, and
`Algebra.QuasiFiniteAt R q` are precisely the source hypotheses under which
the splitting exists.  The `Exists` is appropriate here because the source
asserts existence of a complement; no public definition chooses one by
`Classical.choice`.  The `q`-dependent base-completion algebra is locally
specified by `Relative.mapAlgebra q` and is not registered globally.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/QuasiFinite.lean` | `AdicCompletion.AtPrime.TensorProduct.exists_prodAlgEquiv_of_quasiFiniteAt` | `:= sorry` | pending |
