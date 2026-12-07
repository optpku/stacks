# Proof Debt: Strict Henselization Tensor Products

| File | Declaration | Status |
| --- | --- | --- |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.closedPointIdeal_isPrime` | pending tensor-prime ideal computation |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.closedPoint_asIdeal_eq` | pending residue-kernel computation |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.left_mem_minimalPrimes` | pending flatness of the left structural map |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.right_mem_minimalPrimes` | pending flatness of the right structural map |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.pairIdeal_le_iff_pair_eq` | pending ideal-contraction comparison |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.existsUnique_minimalPrime_over_pair` | pending quotient-tensor and strict-henselization transport |
| `Henselian/StrictHenselization/TensorProduct/MinimalPrime.lean` | `IsStrictHenselizationOf.TensorProduct.bijective_minimalPrimes` | pending fiberwise uniqueness argument |

The closed-point ideal, residue map, tensor point, localization, structural
maps, and pair ideal are explicit data.  Their axiom audit can still report
`sorryAx` inherited through proposition-valued primality proofs and bundled-map
law fields, but the ideal carriers and underlying functions are fixed by the
displayed formulas.  Likewise, `minimalPrimePair` has explicit ideal carriers;
its local proof debt is confined to the minimal-prime membership fields
supplied by `left_mem_minimalPrimes` and `right_mem_minimalPrimes`.  No carrier
or ring map is selected by a deferred existence theorem.

The historical chapter implementation contained a completed proof of the
final bijection and its supporting calculations.  These rows track the
refactoring of that proof into the finer owner API rather than independent new
mathematical conjectures.
