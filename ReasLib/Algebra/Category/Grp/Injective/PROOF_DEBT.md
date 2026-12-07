# Proof debt: injective abelian groups

## API design

| Declaration | API reason |
|---|---|
| `AddCommGrpCat.injective_iff_divisible` | The result belongs to the categorical abelian-group namespace because its left side is injectivity of `AddCommGrpCat.of J`. The public right side keeps the textbook, pointwise surjectivity condition explicit; `DivisibleBy J ℤ` is useful only as an internal bridge and should not require callers to install a temporary instance. |

The theorem is proposition-valued. The proof may construct extensions from principal ideals internally,
but the API exports no chosen preimage, ideal equivalence, or injective resolution data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `AddCommGrpCat.injective_iff_divisible` | `ReasLib/Algebra/Category/Grp/Injective.lean` | Use Baer's criterion for the forward implication and Mathlib's divisible-group injectivity instance for the reverse implication. |
