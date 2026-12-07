# Adic-completion branch API proof debt

`Branches.lean` is a source-facing owner for the two branch-number invariance
statements under maximal-ideal completion.  The branch invariants and the
henselization/strict-henselization objects are explicit inputs; only the
equalities of the resulting numerical invariants are deferred at the
statement stage.

## API rationale

| Declaration | Reuse | Design reason |
|---|---|---|
| `BranchNumber.eq_completion_of_ringKrullDim_eq_one` | 5/5 | The ordinary branch number is naturally indexed by the chosen henselization.  Keeping `Ah` and its `IsHenselizationOf A Ah` instance explicit preserves the source's branch object instead of hiding a choice, while the one-dimensional hypothesis is stated exactly where completion invariance applies. |
| `GeometricBranchNumber.eq_completion_of_ringKrullDim_eq_one` | 5/5 | The geometric variant has the same completion comparison but requires a separately chosen strict henselization.  A parallel namespace/API avoids conflating ordinary and geometric branch data and lets downstream consumers retain their own residue-field choices. |

Both declarations use the canonical `AdicCompletion (maximalIdeal A) A`
construction and ordinary `ringKrullDim`; no extra finite-presentation,
excellent, or algebra-equivalence assumptions are introduced.  The completed
henselization types remain explicit type parameters because their branch
numbers are data-dependent invariants, not propositions from which a witness
should be chosen.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Branches.lean` | `BranchNumber.eq_completion_of_ringKrullDim_eq_one` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Branches.lean` | `GeometricBranchNumber.eq_completion_of_ringKrullDim_eq_one` | `:= sorry` | pending |

The two theorem bodies are proposition-valued proof debt; no branch number,
henselization, completion, or other computational data is supplied by
`sorry`.
