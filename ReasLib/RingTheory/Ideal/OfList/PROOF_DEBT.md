# Proof debt: `Ideal.ofList`

## `Ideal.ofList_le_iff`

- **Statement:** `Ideal.ofList rs ≤ I ↔ ∀ r ∈ rs, r ∈ I` for a semiring `R`.
- **Role:** the reusable finite-list generator interface; it is independent of regular sequences.
- **Suggested proof:** unfold `Ideal.ofList`, apply `Ideal.span_le`, and simplify membership in the
  list predicate.
- **Dependencies:** `Ideal.ofList`, `Ideal.span_le`, and list membership lemmas from mathlib.
- **Current debt:** statement-stage placeholder (`:= sorry`).
