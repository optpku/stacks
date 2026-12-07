# Truncated Cohen rings

| API | Role | Design reason |
| --- | --- | --- |
| `IsCohenRing.quotient_span_residueChar_pow_charP` | characteristic bridge | The residue characteristic and positive exponent determine the quotient characteristic. Keeping this as a named theorem lets callers install the scoped `CharP` fact without a global instance for every truncation. |
| `IsCohenRing.quotient_charP_of_eq` | named-ideal view | Proofs commonly give the power ideal a local name. Taking its defining equality explicitly preserves the exact quotient carrier and avoids fragile typeclass unification through a local `let`. |
| `IsCohenRing.zmodPow_quotient_formallySmooth` | canonical algebra theorem | This is the source's main algebra-level statement. Its conclusion installs the canonical `CharP` proof and `ZMod.algebra` only in a scoped `letI`, so callers do not have to rebuild them and the leaf does not register competing global instances. |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth` | ring-hom view | Adic lifting consumers use the algebra map directly. The companion avoids rebuilding `RingHom.formallySmooth_algebraMap` at each call while using exactly the same scoped instances as the algebra theorem. |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth_of_eq` | named-ideal ring-hom view | This companion accepts the same explicit ideal equality as the characteristic view and retains the caller's scoped `CharP` and `Algebra` instances. It is the stable boundary for adic proofs whose quotient ideal is locally named. |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth_of_eq_nat` | natural-index named-ideal view | The consumer's induction stores the exponent as `N : ℕ`; this companion avoids a subtype-to-Nat instance mismatch while preserving the same ideal equality and scoped instances. |

No concrete algebra structure is defined from a deferred proof.  The two formal-smoothness
statements install `IsCohenRing.quotient_span_residueChar_pow_charP` and `ZMod.algebra` only inside
their propositions, so all three owner declarations remain Prop-valued proof debt.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `IsCohenRing.quotient_span_residueChar_pow_charP` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `IsCohenRing.quotient_charP_of_eq` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `IsCohenRing.zmodPow_quotient_formallySmooth` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth_of_eq` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `IsCohenRing.zmodPow_quotient_algebraMap_formallySmooth_of_eq_nat` | `ReasLib/RingTheory/Completion/CohenRing/Truncation.lean` | `:= sorry` |
| `cohenRing_zmodPow_quotient_formallySmooth` | `stacks_project/Chap10/Lemma_10_160_7.lean` | source-facing bridge, `:= sorry` |
| `cohenRing_zmodPow_quotient_algebraMap_formallySmooth` | `stacks_project/Chap10/Lemma_10_160_7.lean` | source-facing ring-hom bridge, `:= sorry` |
