# Finite-length support proof debt

This leaf records the local Noetherian finite-module criterion identifying
finite length with support at the closed point.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Module.support_eq_singleton_closedPoint_iff_isFiniteLength` | 5/5 | The support equality is the geometric form used by spectrum arguments, while `IsFiniteLength R M` is the algebraic form used by length arguments.  Keeping both sides in one iff avoids repeated local-ring and finite-module glue. |

The source assumptions are retained: `IsLocalRing R`, `IsNoetherianRing R`,
`Module.Finite R M`, and `[Nontrivial M]`.  The nontriviality condition is
explicitly an instance because it is the canonical fact needed to identify the
support with a singleton rather than the empty set.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Module/Support/FiniteLength.lean` | `Module.support_eq_singleton_closedPoint_iff_isFiniteLength` | `:= sorry` | pending |
