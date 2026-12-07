# Proof debt: products of henselian pairs

The product ideal is the existing `Ideal.pi` construction.  The API separates
the component projection theorem from the canonical product instance and then
packages the source equivalence as an iff.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `HenselianRing.of_pi` | Explicit component projection from a henselian product.  It avoids making component henselianity an instance derived in the reverse direction, which would create a typeclass cycle. | `:= sorry` |
| `pi_henselianRing` | Canonical product instance from component pairs; this is the natural direction for typeclass search. | `:= sorry` Prop instance |
| `henselianRing_pi_iff` | Source-facing equivalence (`Lemma 15.11.11`, tag `0ATD`) for users who need both directions in one proposition. | `:= sorry` |

The index type is unrestricted, matching pointwise products and avoiding an
unnecessary finiteness condition.

## Proof-unit manifest

1. `HenselianRing.of_pi` --
   `ReasLib/RingTheory/Henselian/Product.lean`.
2. `pi_henselianRing` -- same file.
3. `henselianRing_pi_iff` -- same file.
