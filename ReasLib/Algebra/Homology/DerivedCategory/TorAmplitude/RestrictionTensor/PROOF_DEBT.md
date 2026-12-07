# Proof Debt: Tensor Product After Restriction of Scalars

`DerivedCategory.HasTorAmplitudeIn.tensor_restrictScalars` keeps the ring map explicit, because the
restricted scalar action depends on that datum. It adds the two input intervals, matching the
derived tensor support formula, and returns the result after canonical restriction of scalars.

The proof transports tensor tests through the restriction/tensor comparison and combines the two
Tor-amplitude bounds. This sole declaration in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/RestrictionTensor.lean`
has body exactly `:= sorry`.
