# Empty associated-prime proof debt

All theorem obligations in `Empty.lean` are proposition-valued statement-stage
placeholders.  The file introduces no new set or witness owner.

| API | Proof obligation |
| --- | --- |
| `associatedPrimes.eq_empty_iff_subsingleton` | Combine `associatedPrimes.eq_empty_of_subsingleton` with `associatedPrimes.nonempty`; use nontriviality only in the contradiction branch. |
| `associatedPrimesOfModule.eq_empty_of_subsingleton` | Unfold exact association, or use `associatedPrimesOfModule_subset_associatedPrimes` and Mathlib's empty-set theorem.  No Noetherian argument belongs here. |
| `associatedPrimesOfModule.nonempty` | Transport `associatedPrimes.nonempty` across `associatedPrimesOfModule_eq_associatedPrimes`. |
| `associatedPrimesOfModule.eq_empty_iff_subsingleton` | Transport the canonical iff across `associatedPrimesOfModule_eq_associatedPrimes`. |

## API design reasons

- `associatedPrimes.eq_empty_iff_subsingleton` is the canonical owner because it
  extends Mathlib's existing radical-based API and works for commutative semirings.
- `associatedPrimesOfModule.eq_empty_iff_subsingleton` is the source-semantic bridge:
  Stacks uses exact annihilators, which agree with Mathlib's set in the Noetherian
  setting.
- The set-first orientation follows the standard `eq_empty_iff_*` naming family.
  The source's reverse orientation is obtained with `.symm`, not a root-level alias.
- The exact empty direction is separated because it does not require Noetherianity;
  the exact nonempty direction is separated because it does.  This keeps downstream
  assumptions minimal and supports directional use without unpacking the iff.
- No chosen associated prime is exposed.  Nonemptiness is proposition-valued, so the
  public API does not freeze a noncanonical `Classical.choose` witness.
