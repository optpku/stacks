# Proof debt: Galois integral-closure branch invariants

This leaf specializes Mathlib's Galois ramification-inertia API to the
integral closure of a discrete valuation ring in a finite Galois extension of
its fraction field.  It exposes the source-oriented equalities and arithmetic
consequences without choosing or enumerating branches.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.Ramification.ramificationIdx_eq_ramificationIdxIn` | `Ideal.ramificationIdxIn_eq_ramificationIdx` for the canonical integral-closure Galois action, with equality reversed. | `:= sorry` |
| `integralClosure.Ramification.inertiaDeg_eq_inertiaDegIn` | `Ideal.inertiaDegIn_eq_inertiaDeg` for the same action, with equality reversed. | `:= sorry` |
| `integralClosure.Ramification.one_le_ramificationIdxIn` | `Ideal.ramificationIdxIn_ne_zero` followed by `Nat.one_le_iff_ne_zero`. | `:= sorry` |
| `integralClosure.Ramification.one_le_inertiaDegIn` | `Ideal.inertiaDegIn_ne_zero` followed by `Nat.one_le_iff_ne_zero`. | `:= sorry` |
| `integralClosure.Ramification.fundamentalIdentity` | Mathlib's Galois fundamental identity plus `IsGalois.card_aut_eq_finrank`. | `:= sorry` |

## Owner files

| Declaration | Owner file |
| --- | --- |
| `integralClosure.Ramification.ramificationIdx_eq_ramificationIdxIn` | `ReasLib/FieldTheory/Galois/IntegralClosure/Ramification.lean` |
| `integralClosure.Ramification.inertiaDeg_eq_inertiaDegIn` | `ReasLib/FieldTheory/Galois/IntegralClosure/Ramification.lean` |
| `integralClosure.Ramification.one_le_ramificationIdxIn` | `ReasLib/FieldTheory/Galois/IntegralClosure/Ramification.lean` |
| `integralClosure.Ramification.one_le_inertiaDegIn` | `ReasLib/FieldTheory/Galois/IntegralClosure/Ramification.lean` |
| `integralClosure.Ramification.fundamentalIdentity` | `ReasLib/FieldTheory/Galois/IntegralClosure/Ramification.lean` |
