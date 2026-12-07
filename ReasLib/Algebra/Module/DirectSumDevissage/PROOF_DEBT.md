# Proof debt: successive quotients of a direct-sum dévissage

The public data owners `successorIndex` and `successiveQuotient` are deterministic abbreviations and
carry no deferred data.  All theorem debt in this directory is proposition-valued; no declaration
exposes a chosen complement or a chosen linear equivalence.

## API design rationale

- `successorIndex` and `successiveQuotient` are deterministic abbreviations under the
  `DirectSumDevissage` namespace.  They expose the mathematical objects that downstream users
  repeatedly need without exporting the non-canonical complement selected at a successor stage.
- The main decomposition is a `Nonempty` statement because a complement is generally not
  canonical.  This preserves the source's existence meaning while preventing a public choice from
  becoming an accidental data owner.
- The index universe is written as `Type (w + 1)` because a subtype of `Ordinal.{w}` has that
  carrier universe; leaving this implicit would make later direct-sum statements harder to reuse.
- The Kaplansky equivalence is in `Module`, where its conclusion lives, and is split into two
  directional theorems plus an iff.  This gives proof consumers a targeted API and avoids forcing
  them to unpack a large conjunction or an existential package.

| Declaration | Deferred argument |
| --- | --- |
| `DirectSumDevissage.nonempty_linearEquiv_successiveQuotients` | Use ordinal induction on the stages, choose a complement only inside the proof via `exists_predecessorStage_isCompl`, identify each complement with its successor quotient, prove the resulting family is independent and spans `M`, then apply Mathlib's `iSupIndep.linearEquiv` and transport across the componentwise quotient equivalences. |

## Kaplansky equivalence

| Declaration | Deferred argument |
| --- | --- |
| `Module.exists_kaplanskyDevissage_of_isDirectSumOfCountablyGenerated` | Unpack the internal direct-sum predicate, well-order its summands, and take ordinal partial sums; use the canonical direct-sum independence and spanning API to verify the devissage axioms and countable successor quotients. |
| `Module.isDirectSumOfCountablyGenerated_of_kaplanskyDevissage` | Choose successor complements only inside the proof, apply the successive-quotient decomposition, and package its countably generated factors with the internal direct-sum characterization. |
| `Module.isDirectSumOfCountablyGenerated_iff_hasKaplanskyDevissage` | Combine the two directional statements. |
