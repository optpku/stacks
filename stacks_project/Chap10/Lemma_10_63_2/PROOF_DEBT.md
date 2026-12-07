# API rationale: Lemma 10.63.2

The chapter entry is a tagged recall of `associatedPrimesOfModule.subset_support`.  Its
Mathlib-facing companion is `associatedPrimes.subset_support`, with
`IsAssociatedPrime.mem_support` as the fine-grained pointwise eliminator.  All three live in
`ReasLib.RingTheory.Ideal.AssociatedPrime.Module`, so downstream files need no Chap10 import.
