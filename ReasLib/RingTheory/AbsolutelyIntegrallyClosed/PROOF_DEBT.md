# Proof debt: absolutely integrally closed rings

This file is the root owner for the intrinsic `IsAbsolutelyIntegrallyClosed`
class.  The class is Prop-valued and records the actual splitting condition;
the polynomial/root API is exposed separately so downstream code need not
unfold the class field.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsAbsolutelyIntegrallyClosed` | Canonical class owner: every monic polynomial over the ring splits.  It is a real source condition, not a vacuous marker. | Prop class |
| `IsAbsolutelyIntegrallyClosed.of_isAlgClosed` | Canonical field specialization, allowing Mathlib's algebraically closed field instance to feed the ring property. | `:= sorry` Prop instance |
| `IsAbsolutelyIntegrallyClosed.exists_root` | Root-extraction view for a nonconstant monic polynomial; avoids exposing the splitting witness. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.isAlgClosed` | Field converse, useful for switching between ring and field vocabulary. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.of_exists_root` | Constructor from the root criterion; keeps the class owner separate from its equivalent external formulation. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.iff_forall_monic_exists_root` | Source-facing equivalence (tag `0DCM`) and a compact downstream rewrite rule. | `:= sorry` |

The class and its field contain no computational data.  Proof debt is limited
to the splitting/root laws; the field specialization preserves the ambient
field assumptions rather than adding a noetherian hypothesis.

## Proof-unit manifest

1. `IsAbsolutelyIntegrallyClosed.of_isAlgClosed` --
   `ReasLib/RingTheory/AbsolutelyIntegrallyClosed.lean`.
2. `IsAbsolutelyIntegrallyClosed.exists_root` -- same file.
3. `IsAbsolutelyIntegrallyClosed.isAlgClosed` -- same file.
4. `IsAbsolutelyIntegrallyClosed.of_exists_root` -- same file.
5. `IsAbsolutelyIntegrallyClosed.iff_forall_monic_exists_root` -- same file.

The historical Definition 15.14.1 and Lemma 15.14.2 files contained completed
proofs of these facts.  The rows record migration of those proofs into the
canonical class owner.
