# Graded natural-to-integer integration

This leaf is a compatibility/integration facade: it combines Mathlib's graded-module API with the
grading-independent action owner in `ReasLib.Algebra.Group.Action.NatInt`.  It declares no data or
theorem and therefore carries no local proof debt.

Integration decision: `keep_source` as a compatibility import facade; the concrete action and its
normalization bridge belong to the lower group-action leaf (`promote`).

## API design reasons

- The action was moved out of `GradedModule` because its type has no graded-ring or module input.
  Keeping the old placement would force unrelated users to import the graded-module stack.
- This facade remains because existing graded files already import it as their integration point.
  It reexports the lower owner without a compatibility alias or second instance, so new code sees
  only `AddAction.natInt`.

No obligations remain in this facade; see `Algebra/Group/Action/NatInt/PROOF_DEBT.md`.
