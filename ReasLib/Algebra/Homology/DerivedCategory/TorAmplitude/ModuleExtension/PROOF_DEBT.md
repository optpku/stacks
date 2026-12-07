# Proof Debt: Module Tor Dimension Under Scalar Extension

`ModuleCat.HasFiniteFlatResolutionLengthLE.extendScalars` is the constructive resolution-side
statement and preserves the explicit length bound. `ModuleCat.HasTorDimensionLE.extendScalars` is
the invariant-side companion used by derived arguments. Keeping both avoids repeatedly crossing
the resolution equivalence at call sites.

Both declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/ModuleExtension.lean`
have body exactly `:= sorry`. Their proofs tensor a finite flat resolution along a flat map and use
the FlatResolution equivalence; no resolution is returned as data.
