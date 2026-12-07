# Proof Debt: Noetherian Adic Completions

`Noetherian.lean` has one explicit data owner,
`AdicCompletion.quotientExtensionEquiv`. It is constructed from Mathlib's first isomorphism
theorem and has no `sorryAx` dependency. The remaining deferred declarations are Prop-valued.

## API rationale

| Declaration | Reuse | Design reason |
|---|---|---|
| `IsAdicComplete.isNoetherianRing` | 5/5 | The criterion consumes explicit completeness and finite-generation evidence for `I`; ordinary hypotheses avoid a temporary completeness instance and keep the theorem usable in source-facing bridges. |
| `AdicCompletion.quotientExtensionEquiv` | 5/5 | This concrete `AlgEquiv` is the quotient comparison needed by every Noetherianity transport.  The finite-generation proof is explicit because the kernel comparison depends on it; no quotient witness is hidden behind an existential. |
| `AdicCompletion.quotientExtensionEquiv_mk` | 5/5 | The representative computation is the stable specification of the quotient datum, so consumers need not unfold the first-isomorphism construction or its kernel equality. |
| `AdicCompletion.quotientExtension_isNoetherianRing` | 4/5 | This isolates transport of the quotient Noetherian instance and keeps the quotient-level conclusion separate from the stronger completion-ring conclusion. |
| `AdicCompletion.isNoetherianRing` | 5/5 | The completion theorem belongs in the `AdicCompletion` namespace, with the ideal and finite-generation evidence explicit and the quotient Noetherian fact inferred canonically. |
| `AdicCompletion.instIsNoetherianRing` | 5/5 | Noetherianity of a completion of a Noetherian ring is canonical typeclass data, so this specialization is an instance that delegates to the named theorem instead of duplicating it. |
| `adicCompletion_isNoetherian_and_isAdicComplete` | 3/5 | Compatibility view for the former conjunctive chapter statement; it is retained for source navigation and does not replace the separate canonical APIs. |
| `adicCompletion_isNoetherianRing` | 3/5 | Compatibility view for the former root theorem, retained while downstream chapter consumers migrate to the canonical instance. |

The namespace split is intentional: quotient comparison and completion-level
properties belong to `AdicCompletion`, while the generic criterion belongs to
`IsAdicComplete`.  Only the canonical Noetherian fact is an instance; proof
evidence remains explicit so typeclass search does not acquire a proof-local
cycle.

| Proof unit | Required mathematical content |
|---|---|
| `IsAdicComplete.isNoetherianRing` | Use the associated graded ring of the finitely generated ideal, lift finite homogeneous generators of each initial ideal, and use completeness and Hausdorffness to generate every ideal of the ring. |
| `AdicCompletion.quotientExtensionEquiv_mk` | Unfold the quotient comparison and apply the first-isomorphism computation on a quotient representative. |
| `AdicCompletion.quotientExtension_isNoetherianRing` | Transport the quotient Noetherian instance across `AdicCompletion.quotientExtensionEquiv`. |
| `AdicCompletion.isNoetherianRing` | Apply `IsAdicComplete.isNoetherianRing` to the extended ideal, using `AdicCompletion.isAdicComplete_self`, finite generation under ideal map, and the quotient comparison. |
| `AdicCompletion.instIsNoetherianRing` | Specialize `AdicCompletion.isNoetherianRing` using `I.fg_of_isNoetherianRing` and the canonical quotient Noetherian instance. |
| `adicCompletion_isNoetherian_and_isAdicComplete` | Compatibility bridge pairing `AdicCompletion.isNoetherianRing` with `AdicCompletion.isAdicComplete_self`. |
| `adicCompletion_isNoetherianRing` | Compatibility bridge to the global `AdicCompletion.instIsNoetherianRing` instance. |
