# Proof Debt: ACCP Factorization

The owner is proposition-valued and introduces no factor multiset as public data.  Its proof
should construct the canonical `WfDvdMonoid` from the well-founded principal-ideal relation and
then apply `WfDvdMonoid.not_unit_iff_exists_factors_eq`, discarding only the nonemptiness field.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `UniqueFactorizationDomain/ACCP` | `Ideal.exists_irreducible_factorization_of_accp` | Convert ACCP on principal ideals to `WfDvdMonoid`, then extract the irreducible multiset for a nonzero nonunit. |
| `UniqueFactorizationDomain/ACCP` | `Ideal.hasIrreducibleFactorizations_of_accp` | Package the elementwise bridge into `UniqueFactorizationMonoid.HasIrreducibleFactorizations` for the UFD criterion. |
