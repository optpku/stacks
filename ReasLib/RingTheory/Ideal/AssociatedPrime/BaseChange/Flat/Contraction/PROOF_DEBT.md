# Proof debt: contraction from a flat prime quotient

This leaf contains one statement-first placeholder.

| Declaration | Reason | Discharge route |
| --- | --- | --- |
| `associatedPrimesOfModule.BaseChange.Flat.under_eq_of_mem_quotient` | The current proof is source-owned and expands regularity after tensoring, quotient presentations, and exact-annihilator witnesses. | Rebuild the proof from `Ideal.Quotient.Map.quotientEquivTensor`, flat base-change regularity, and the exact associated-prime witness API; the target ideal's primality should continue to be derived from `hq`. |
