# Adic-completion algebraization proof debt

This leaf owns the algebraization criterion first at the ring-map level and
then as an algebra-compatible companion.  Both results are genuine existence
statements; no public datum is selected by choice.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.Algebraization.exists_finiteType_of_kernelCotangent_annihilated` | 5/5 | The ring-hom form is the weakest reusable owner: the target needs only a commutative ring structure.  Surjectivity and annihilation of the kernel cotangent module are explicit mathematical hypotheses, and the output asserts existence of a finite-type algebra whose completion is ring-equivalent to the target. |
| `AdicCompletion.Algebraization.exists_finiteTypeAlgEquiv_of_kernelCotangent_annihilated` | 5/5 | The `AlgHom` companion preserves the given `A`-algebra structure and returns an `A`-algebra equivalence.  It is separate from the root theorem so ring-level callers do not acquire an artificial target algebra structure. |

The Noetherian and finite-type hypotheses remain exactly where the
algebraization theorem needs them.  The exponent `c` and annihilator inclusion
are explicit rather than hidden in a package.  The existential `D` and
`Nonempty` equivalence faithfully express the source's noncanonical existence;
the library does not publish a raw `Classical.choice` of an algebraization.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Algebraization.lean` | `AdicCompletion.Algebraization.exists_finiteType_of_kernelCotangent_annihilated` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Algebraization.lean` | `AdicCompletion.Algebraization.exists_finiteTypeAlgEquiv_of_kernelCotangent_annihilated` | `:= sorry` | pending |
