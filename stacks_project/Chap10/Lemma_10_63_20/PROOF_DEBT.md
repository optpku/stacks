# API integration rationale: Lemma 10.63.20

The chapter's finite-type theorem is now the source-faithful specialization `Algebra.FiniteType.exists_nonZeroDivisor_nonunit_of_pos_ringKrullDim` in ReasLib. The former chapter proof mixed three independent layers and had already become brittle under changes to set preimages.

The underlying reusable theorem is `nonZeroDivisors.exists_nonunit_of_infinite_maximalSpectrum`: it drops the base field, algebra structure, finite-type hypothesis, and dimension assumption, retaining only `[IsNoetherianRing R]` and `[Infinite (MaximalSpectrum R)]`. The finite-type leaf separately derives the infinite-spectrum fact from positive Krull dimension. This separation avoids proof-local `letI` reconstruction in downstream statements while preserving the exact source conclusion.
