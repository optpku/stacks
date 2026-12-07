# Proof debt: Cohen--Macaulay field tensor products

The symmetric disjunction is the canonical theorem.  Left and right
specializations are retained because instance-driven call sites naturally
have one finite-type hypothesis available without a disjunction term.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `CohenMacaulayRing.tensorProduct_of_essFiniteType` | Symmetric owner: essential finite type of either field extension suffices for the tensor product to be Cohen--Macaulay. | `:= sorry` |
| `CohenMacaulayRing.tensorProduct_of_essFiniteType_left` | Left instance specialization, avoiding repeated `Or.inl inferInstance`. | `:= sorry` |
| `CohenMacaulayRing.tensorProduct_of_essFiniteType_right` | Right instance specialization, paired with the left view and preserving tensor symmetry. | `:= sorry` |

No global Cohen--Macaulay instance is registered because the base field and
both algebra structures are explicit mathematical inputs.

## Proof-unit manifest

1. `CohenMacaulayRing.tensorProduct_of_essFiniteType` --
   `ReasLib/RingTheory/CohenMacaulay/TensorProduct/FieldExtension.lean`.
2. `CohenMacaulayRing.tensorProduct_of_essFiniteType_left` -- same file.
3. `CohenMacaulayRing.tensorProduct_of_essFiniteType_right` -- same file.
