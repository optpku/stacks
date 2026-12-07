# Natural-to-integer action proof debt

`AddAction.natInt` is concrete data built by `AddAction.compHom` from the canonical cast
`Int.ofNatHom`; it has no deferred data or law fields.  Only the simp-normalization theorem is a
statement-stage proof obligation.

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `AddAction.natInt` | `promote` | The grading-independent global action is reusable outside any chapter or graded module; its data is built by Mathlib's `AddAction.compHom`. |
| `AddAction.natIntIsCancel` | `promote` | Cancellation is a genuine global property of the concrete translation, and exposing it as an instance lets graded coordinate corollaries infer the usual `ℕ`-to-`ℤ` fibre uniqueness without chapter-local `letI` blocks. |
| `AddAction.nat_vadd_int` | `promote` | A reusable simp bridge to the canonical cast expression. |
| `AddAction.nat_vadd_int_point_injective` / `_scalar_injective` | `promote` | The two concrete fibre-injectivity directions are repeatedly needed by graded projection and power-kernel APIs; naming them once keeps downstream statements at the semantic `Function.Injective` boundary. |

The underlying `AddAction.compHom` and `Int.ofNatHom` are `reuse_existing` Mathlib declarations.

## API design reasons

- The owner lives under `Algebra/Group/Action`, not `Algebra/Module/GradedNatInt`: translation of
  integers by naturals does not require a ring, module, or grading.  Non-graded users therefore do
  not import the graded-module stack.
- `AddAction.natInt` is the unique global owner.  Its inherited `VAdd` is used by notation, so no
  competing standalone `VAdd ℕ ℤ` instance is introduced.
- `AddAction.natIntIsCancel` is separate from `AddAction.natInt`: an action does not imply freeness or
  cancellation in general, while this concrete translation has both directions.  Keeping the fact
  as a canonical instance gives downstream APIs the intended automatic inference and does not alter
  unrelated action search.
- The name is short because the namespace already identifies the structure; the domain and target
  are the only remaining semantic information.
- `AddAction.nat_vadd_int` is a simp bridge rather than a second definition.  Human-facing
  statements can normalize `n +ᵥ i` to `(n : ℤ) + i` without unfolding the action construction.
- The point/scalar injectivity theorems are separate from the `IsCancelVAdd` instance because they
  are proposition-level, argument-oriented views of that global fact.  Their names identify which
  coordinate varies, so a kernel degree function can be passed directly without a local lambda proof.

## Deferred obligations

| API | Deferred side |
| --- | --- |
| `AddAction.nat_vadd_int` | normalization of `AddAction.compHom` to integer addition |
| `AddAction.natIntIsCancel` | the two cancellation laws for the concrete cast translation |
| `AddAction.nat_vadd_int_point_injective` | injectivity of `fun i : ℤ => n +ᵥ i` |
| `AddAction.nat_vadd_int_scalar_injective` | injectivity of `fun n : ℕ => n +ᵥ i` |
