# Proof Debt: Local freeness lifting

The canonical finite-presentation criterion is Mathlib's
`Module.free_quotSMulTop_iff_free`; the source bridge below only specializes its hypotheses to a
Noetherian local ring and a finite module.

| Owner module | Proof unit | Required mathematical content |
| --- | --- | --- |
| `FreeLifting` | `Module.Free.LocalRing.of_regular_quotient` | Install `Module.finitePresentation_of_finite`, identify the principal ideal with a subideal of the local Jacobson radical, and apply `Module.free_quotSMulTop_iff_free`. |
