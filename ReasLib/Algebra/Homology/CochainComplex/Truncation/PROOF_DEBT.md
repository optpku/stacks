# Good-truncation proof debt

- `CochainComplex.bounded_truncGE` packages the strict lower support of `truncGE` with an
  inherited upper support bound.
- `CochainComplex.truncGE_isStrictlyLE` transports an explicit strict upper support bound through
  the cutoff; `bounded_truncGE` is its existential boundedness corollary.
- `CochainComplex.IsTermwiseFlatAlong.truncGE_of_opcycles` and its algebra-map specialization
  transport canonical `Module.FlatAlong` through the degreewise truncation isomorphisms and the
  cutoff opcycles; the restricted-module presentation is recovered by the termwise bridge.
- `CochainComplex.IsTermwiseFinitePresentation.truncGE_of_opcycles` uses the same degreewise
  decomposition with finite-presentation transport.
