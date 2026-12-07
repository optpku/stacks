# API integration rationale: Lemma 10.61.3

The seven-way TFAE has moved to `ReasLib.RingTheory.KrullDimension.FiniteType.ZeroDimensional` as `Algebra.FiniteType.zeroDimensionalTFAE`. The chapter file is now a tagged recall because no clause is chapter-specific.

The reusable leaf also exposes binary finite/infinite maximal-spectrum bridges. This prevents downstream proofs from depending on numeric `List.TFAE.out` indices, which were difficult to read and brittle under clause reordering.
