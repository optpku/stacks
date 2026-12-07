# Restricted-scalar homogeneous-span API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Submodule.component_smul_mem_span` | `promote` | This componentwise closure lemma is the fine-grained step reused by homogeneous-span proofs over a larger scalar ring. |
| `Submodule.spanRestrictScalars_isHomogeneous` | `promote` | The final bridge converts an `S`-span into the canonical `R`-submodule homogeneity predicate without introducing a chapter-specific quotient or presentation. |

## API design reasons

- The algebra grading index `ιA` and module grading index `ιM` are independent.  Only
  `[VAdd ιA ιM]` relates them, which supports `ℕ`-graded rings acting on `ℤ`-graded modules as well as
  equal-index gradings.
- The hypotheses use `Module R S`, `Module S M`, and `IsScalarTower R S M`, rather than forcing an
  `Algebra R S`.  The proof only needs compatible scalar actions and the graded action law.
- Both decompositions are explicit because projection of a general scalar multiple uses components
  of the scalar and of the module element.  They cannot be inferred from the carrier families alone.
- The result is `((Submodule.span S t).restrictScalars R).IsHomogeneous ℳ`.  This preserves the
  standard model in which homogeneous pieces are `R`-submodules and avoids the false strengthening
  that they be `S`-submodules.
- `component_smul_mem_span` is public because it isolates the reusable projection calculation;
  clients proving stability of other `S`-generated submodules need not unfold the final theorem.
- No `local instance` is needed: all scalar compatibility is carried by ordinary explicit
  typeclass inputs, and no proof-dependent instance is installed globally.

## Deferred obligations

Both theorem bodies are statement-stage proof debt.  The scalar span, restriction of scalars, and
direct-sum components are canonical existing data.
