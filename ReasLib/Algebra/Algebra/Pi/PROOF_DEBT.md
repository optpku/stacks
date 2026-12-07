# Proof Debt: Dependent-Product Algebra Maps

## API rationale

| Declaration | Decision and reason |
|---|---|
| `Pi.algebraMap_forall_apply` | Promote the coordinate computation law for Mathlib's canonical `Pi.instAlgebraForall`.  The theorem is lower-level than integral closure, works for `CommSemiring` source components and `Semiring` targets, and prevents downstream code from unfolding an instance or using proof-local instance pins. |

The declaration is tagged as a simp lemma because it reduces a bundled
dependent-product algebra map to the component map without changing the
mathematical object.  No notation or new instance is introduced.

## Proof-unit manifest

| Proof unit | Intended route |
|---|---|
| `Pi.algebraMap_forall_apply` | Unfold the canonical `Pi.instAlgebraForall` algebra map, then use `RingHom.pi_apply` and the evaluation homomorphism formula. |
