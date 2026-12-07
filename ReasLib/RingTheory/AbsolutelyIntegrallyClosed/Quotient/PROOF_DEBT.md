# Proof debt: quotients of absolutely integrally closed rings

The quotient carrier is Mathlib's canonical ideal quotient, so the closure
fact is exposed as a single canonical instance rather than a wrapper type.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsAbsolutelyIntegrallyClosed.quotient` | Closure under `A ⧸ I` (tag `0DCN`).  The ideal is explicit and the instance is canonical, making the result available to quotient polynomial APIs through typeclass search. | `:= sorry` Prop instance |

The declaration carries no non-Prop data and does not assume `I` is prime,
proper, or finitely generated; those would be unwarranted restrictions on the
quotient closure statement.

## Proof-unit manifest

1. `IsAbsolutelyIntegrallyClosed.quotient` --
   `ReasLib/RingTheory/AbsolutelyIntegrallyClosed/Quotient.lean`.

The quotient proof was complete in the historical Lemma 15.14.3 file; this row
tracks its move to the canonical instance owner.
