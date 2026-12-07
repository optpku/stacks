# Split-quotient normalization provenance

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
License: Apache-2.0; full upstream LICENSE retained here.
Design comparison: TauCetiProject/TauCeti commit 76eb167bacad4b75ea1cb657b4db1d7efb788022,
AlgebraicGeometry/PicardFunctor/Relative.lean.

ReasLib's section-normalization additive calculation is extracted into
GroupTheory/QuotientGroup/Splitting.lean. The ambient group is commutative;
the retract only needs an additive-group structure. The canonical quotient,
kernel and additive equivalence remain Mathlib data. The construction computes
b - i(r b), its inverse is the quotient map on ker r; map formulas and naturality
are proved. Relative Picard retains only a thin compatible abbreviation.

The other new generic leaf, ModelTheory/Definability/FiniteProducts.lean,
is ReasLib's direct use of Mathlib Set.Definable.image_comp; it does not copy
the real-only Sundog data owner or import the Sundog application package.
