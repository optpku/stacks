# Proof Debt: p-basis existence

| Declaration | Intended proof unit |
|---|---|
| `FieldExtension.PBasis.exists_extension` | Run the p-independent-family Zorn argument and prove the maximal family generates `K` over the Frobenius compositum. |
| `FieldExtension.PBasis.exists_basis` | Start with the empty family, apply `exists_extension`, and transport the resulting index to the universe of `K`. |

## API design reasons and manifest

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.exists_extension` | Returns the larger index, family, and embedding existentially because Zorn extension is not canonical; the equation on the embedded subfamily is part of the proposition. |
| `FieldExtension.PBasis.exists_basis` | States genuine existence of some index and family without exporting a `Classical.choose` p-basis. |

Both declarations in `ReasLib/FieldTheory/PBasis/Existence.lean` have bodies
exactly `:= sorry`.
