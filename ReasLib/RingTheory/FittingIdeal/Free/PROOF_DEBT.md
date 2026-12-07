# Fitting ideals of finite free modules

## API design reasons

| Declaration | Design reason |
|---|---|
| `FittingIdeal.free_eq_bot_or_top` | Owns the complete piecewise computation in the Fitting namespace.  The statement uses intrinsic `fittingIdeal` directly; the identity presentation is proof infrastructure rather than public input. |
| `FittingIdeal.free_eq_bot_of_lt` | Accepts the strict inequality naturally available in the vanishing branch and avoids forcing callers to simplify the conditional formula. |
| `FittingIdeal.free_eq_top_of_le` | Accepts the complementary weak inequality and provides the unit-ideal rewrite used by generator-bound arguments. |

The ring is explicit because it is not recoverable from a standalone theorem name, while `n` and
`k` are the only mathematical indices.  The module `Fin n -> R` carries canonical finite-free
instances; no finiteness proof, basis, presentation map, local instance, or notation is requested.
Writing `fittingIdeal` rather than the scoped `Fit[...]` macro keeps the owner usable without a
notation import.

The leaf directly imports the intrinsic Fitting owner, which supplies both the public datum and
its presentation comparison.  No chapter dependency is introduced.

## Proof-unit manifest

The following declarations in `ReasLib/RingTheory/FittingIdeal/Free.lean` have body exactly
`:= sorry`:

- `FittingIdeal.free_eq_bot_or_top`;
- `FittingIdeal.free_eq_bot_of_lt`;
- `FittingIdeal.free_eq_top_of_le`.

The main proof computes the intrinsic ideal using the identity surjective presentation and then
evaluates the corresponding minor ideal in the two index ranges.  The two corollaries specialize
that formula.  All declarations are proposition-valued; the leaf introduces no concrete data.
