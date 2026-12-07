# Graded adic-completion API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `AdicCompletion.Graded.Realization` | `promote` | The realization bundle owns explicit quotient presentations, gradings, equivalences, and finiteness facts needed by more than one completion argument. |
| `Realization.decomposition` / `gradedSMul` / `finite` | `promote` | These are canonical projections of a chosen realization; registering the structure fields as instances lets downstream constructors infer the facts attached to that same bundle. |
| `AdicCompletion.Graded.Realization.nonempty` | `keep_source` | The existence theorem packages the source-facing successor-kernel hypotheses and returns the concrete realization owner without exposing a choice. |
| `AdicCompletion.Graded.degreewiseLimitMap_isIso` | `promote` | The degreewise isomorphism is a reusable consequence of the generic completion comparison and the shared `PNat` degreewise limit map. |
| `ModuleCat.restrictScalars`, `GradedModule.zeroPieceModule`, and `GradedModule.PNat.limitMap` | `reuse_existing` | Scalar restriction, degree-zero actions, and degreewise cone maps already have neutral owners in ReasLib. |

## API design reasons

- The ring grading is `𝒜 : ℕ → Submodule ℤ A`.  Homogeneous pieces of a commutative ring are
  additive subgroups, not generally `A`-ideals; this keeps polynomial and ordinary internally graded
  rings in the same model.
- `Realization` stores the quotient presentation, grading, equivalences, and finite module as
  concrete fields.  Only coherence and existence propositions remain deferred; no `Nonempty` or
  public `Classical.choice` hides the realizing module.
- The bracketed structure fields are promoted as instances only through projections of an existing
  `Realization` value.  They do not invent a global decomposition or graded action for arbitrary
  carriers, so this is a canonical bundled-instance pattern rather than an instance diamond.
- The quotient membership equivalence is explicit and pointwise in `(n, d, x)`, giving downstream
  proofs a fine-grained bridge instead of requiring them to unfold the quotient presentation.
- `degreewiseLimitMap_isIso` asks for the actual cone degree-preservation and annihilation data and
  the one ambient `IsIso` comparison.  It does not force a chosen period, presentation witness, or
  adic instance into the public theorem.

## Deferred obligations

The realization existence, quotient-membership coherence, and degreewise isomorphism proofs are
proposition-valued statement-stage debt.  The quotient systems, grading, equivalences, and module
carrier remain explicit data owners.

## Proof-unit manifest

| File | Declaration | Status |
| --- | --- | --- |
| `AdicCompletion/Graded.lean` | `AdicCompletion.Graded.Realization.nonempty` | pending existence proof |
| `AdicCompletion/Graded.lean` | `AdicCompletion.Graded.degreewiseLimitMap_isIso` | pending isomorphism proof |

`Realization.of` is a complete concrete constructor and has no `sorryAx` dependency.
