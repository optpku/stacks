# Completed universe-lift comparison proof debt

This leaf lifts `ULift.atPrimeEquiv` to maximal-ideal completions.  It owns one
explicit ring equivalence and two proposition-valued specifications, keeping
universe transport out of downstream completion arguments.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `ULift.atPrimeCompletionEquiv` | 5/5 | `AdicCompletion.mapLocalEquiv` is the canonical way to complete the universe-lifted local-ring equivalence.  Naming the result gives later local and completed-fiber APIs a stable data owner. |
| `ULift.atPrimeCompletionEquiv_apply_algebraMap` | 5/5 | The dense-image formula is the primary computational interface: it states that completion transport agrees with `ULift.atPrimeEquiv` before completion.  Marking it `simp` supports routine coefficient reductions. |
| `ULift.atPrimeCompletionEquiv_evalₐ` | 5/5 | Compatibility with every quotient-power evaluation is the finite-stage specification of the completed equivalence and is the reusable bridge for inverse-limit arguments. |

The prime ideal remains explicit and its primality proof remains a canonical
instance.  The completion layer deliberately assumes `CommRing A`, matching
the current `AdicCompletion` owner, while the lower localization equivalence
retains the weaker `CommSemiring` boundary.  No completeness, finiteness, or
Noetherian hypothesis is forced onto the equivalence data.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/ULift.lean` | `ULift.atPrimeCompletionEquiv_apply_algebraMap` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/ULift.lean` | `ULift.atPrimeCompletionEquiv_evalₐ` | `:= sorry` | pending |

`ULift.atPrimeCompletionEquiv` is explicit data built from
`AdicCompletion.mapLocalEquiv`.  Its inherited `sorryAx` is confined to
proposition-valued compatibility fields in that canonical owner; no carrier or
map is supplied by a placeholder.
