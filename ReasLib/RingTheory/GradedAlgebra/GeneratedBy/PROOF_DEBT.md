# Graded-algebra generation API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedAlgebra.GeneratedBy` | `promote` | Generation by an arbitrary homogeneous component is the foundational proposition; it is independent of degree-one notation and any chapter. |
| `GradedAlgebra.generatedBy_of_finset` | `promote` | The constructor bridge consumes an explicit finite family and does not hide a chosen witness. |
| `GradedAlgebra.exists_finset_generated_by` | `promote` | Finite type yields an explicit family in the chosen component, which is the reusable data needed by later arguments. |
| `GradedAlgebra.generatedBy_iff_exists_finset` | `promote` | The `_iff` exposes both directions without replacing the semantic predicate by a witness package. |

## API design reasons

- The degree `d` is an explicit mathematical input.  `GeneratedBy 𝒜 1` is a specialization, so the
  base owner remains useful for Veronese, shifted, and other degree `d` constructions.
- The carrier family is `𝒜 : ι → σ` with `SetLike.GradedMonoid`; direct-sum decomposition is not
  required for algebra generation and is therefore not forced into the assumptions.
- The finite witness is an explicit `Finset S`, while the public predicate remains a `Prop`.  No
  `Classical.choice`, `Nonempty`, or wrapper structure is exposed as computational data.
- `Algebra.FiniteType (𝒜 0) S` is an instance input only for the witness direction.  The semantic
  predicate itself does not pretend finite type is canonical, and no global derived instance is
  installed.
- The short namespace names are sufficient under `GradedAlgebra`; a chapter-specific alias would
  duplicate the owner and make imports less reusable.

## Deferred obligations

The three bridges and the equivalence are proposition-valued statement-stage obligations.  The
finite families in their conclusions are explicit existential data in the mathematical statements,
not fabricated definitions.
