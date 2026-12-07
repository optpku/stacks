# Maps to complete targets proof debt

This leaf owns the universal extension of a linear map from a module to an
already adically complete target.  The extension is explicit linear-map data;
all deferred declarations are proposition-valued completeness or
compatibility facts.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `IsAdicComplete.of_pow_smul_top_eq_bot` | 5/5 | A target killed by a power of `I` is a standard reusable source of adic completeness.  The exponent and annihilation equality remain explicit evidence rather than becoming a noncanonical instance constructor with hidden data. |
| `AdicCompletion.mapToComplete` | 5/5 | The map is determined by functoriality of completion followed by the canonical equivalence from the completion of an already complete target.  Defining the linear map explicitly provides a stable owner for derived and exactness constructions. |
| `AdicCompletion.mapToComplete_of` | 5/5 | This dense-image formula is the pointwise extension specification and is marked `simp` for direct evaluation. |
| `AdicCompletion.mapToComplete_comp_of` | 5/5 | The map-level extension equation is the universal-property form used in compositions and extensionality arguments. |
| `AdicCompletion.mapToComplete_comp_map` | 5/5 | Naturality with respect to a source map prevents every consumer from rebuilding the same completion-functor diagram. |
| `AdicCompletion.mapToComplete_comp_eq_zero` | 4/5 | This exactness-oriented corollary transports a zero composite through completion in the shape needed by complexes. |
| `AdicCompletion.mapToComplete_surjective` | 5/5 | Surjectivity of the dense source map is preserved by the extension, giving a direct quotient/presentation interface for complete targets. |

`IsAdicComplete I Q` is bracketed because completeness is a canonical property
of the target.  The ideal, source map, and any annihilating exponent are
explicit.  No local-ring, Noetherian, or finiteness assumption is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `IsAdicComplete.of_pow_smul_top_eq_bot` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `AdicCompletion.mapToComplete_of` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `AdicCompletion.mapToComplete_comp_of` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `AdicCompletion.mapToComplete_comp_map` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `AdicCompletion.mapToComplete_comp_eq_zero` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteTarget.lean` | `AdicCompletion.mapToComplete_surjective` | `:= sorry` | pending |

`AdicCompletion.mapToComplete` is concrete data and its axiom audit contains
no `sorryAx`; only its specification theorems remain proof debt.
