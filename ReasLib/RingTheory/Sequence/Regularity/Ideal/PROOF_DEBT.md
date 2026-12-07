# Proof debt: regular sequences in ideals

## `RingTheory.Sequence.isRegular_in_ideal_iff`

- **Statement:** `(IsRegular M rs ∧ Ideal.ofList rs ≤ I) ↔
  IsRegular M rs ∧ ∀ r ∈ rs, r ∈ I`.
- **Role:** a thin bridge over the canonical `RingTheory.Sequence.IsRegular` predicate and the
  independent `Ideal.ofList_le_iff` API.
- **Suggested proof:** rewrite `Ideal.ofList_le_iff I rs` in the second conjunct.
- **Current debt:** statement-stage placeholder (`:= sorry`).
