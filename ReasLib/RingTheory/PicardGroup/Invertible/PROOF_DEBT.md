# Proof Debt: Invertible Modules and Rank One

This manifest covers the reusable module-theoretic owners for tags `0B8H` and `0B8I`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `Module.Invertible.instFiniteLocallyFreeOfRankOne` | Combine Mathlib's finite/projective instances for invertible modules with the finite-locally-free criterion, then use localized invertibility and `Module.Invertible.finrank_eq_one` to refine the standard-open cover to rank one. | Prop-valued instance law via `:= sorry` |
| `Module.Invertible.of_finiteLocallyFreeOfRank_one` | Check bijectivity of the contraction map on the rank-one standard-open cover, where it is the evaluation equivalence of a free rank-one module, and descend the local bijectivity. | `:= sorry` proposition |
| `Module.Invertible.iff_finiteLocallyFreeOfRank_one` | Combine the canonical forward instance with the explicit converse constructor without creating an instance loop. | `:= sorry` proposition |
| `ModuleCat.isInvertibleObject_iff_invertible` | Translate a categorical tensor inverse to `Module.Invertible.left`, and conversely use `Module.Dual` with the contraction equivalence to construct a right tensor inverse in `ModuleCat`. | `:= sorry` proposition |
| `ModuleCat.isUnitObject_iff_linearEquiv` | Identify the `ModuleCat` unit with the regular module and convert categorical isomorphisms to and from linear equivalences. | `:= sorry` proposition |
| `ModuleCat.Invertible.tfae` | Compose the rank-one/invertible equivalence, the module/categorical bridge, and the generic one-sided tensor-inverse criterion. | `:= sorry` proposition |

## Data audit

`Module.Invertible.tensorInverseEquivDual` is explicit non-Prop data: it is the deterministic
composition of `TensorProduct.comm` with Mathlib's `Module.Invertible.linearEquivDual`; no new
choice or whole-data `sorry` occurs.  `ModuleCat.Invertible` and its `Core` are transparent
subcategory views.  All six deferred units above are proposition-valued or Prop-valued instance
fields.
