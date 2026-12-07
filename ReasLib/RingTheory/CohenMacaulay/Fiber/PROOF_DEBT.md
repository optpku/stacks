# Proof Debt: Cohen--Macaulay Fibers

The deferred obligations in this directory are proposition-valued.  The
fiber rings, localizations, loci, prime contractions, and tensor-product rings
appearing in their statements are concrete canonical objects.  In particular,
the Noetherian instance used to define the locus is fully proved in
`RingHom/Fiber/FiniteType.lean` and is not part of this debt.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Locus` | `mem_cohenMacaulayFiberLocus_iff_mem_cohenMacaulayLocus` | Compare the local fiber ring with the localization of the ambient residue-field fiber at its canonical prime. |
| `Locus` | `CohenMacaulayFiberDimensionStratum.isOpen_of_finitePresentation_flat` | Prove openness of an exact Cohen--Macaulay fiber-dimension stratum for a flat finitely presented algebra. |
| `Locus` | `isOpen_cohenMacaulayFiberLocus_of_finitePresentation_flat` | Deduce openness of the full Cohen--Macaulay fiber locus. |
| `Locus` | `dense_preimage_cohenMacaulayFiberLocus_of_fiberFiniteType` | Prove fiberwise density of the Cohen--Macaulay locus under the stated finite-type hypotheses. |
| `Decomposition` | `Algebra.CohenMacaulayFiber.Decomposition.nonempty_of_finitePresentation_flat` | Construct the finite product decomposition by the occurring Cohen--Macaulay fiber dimensions.  See `Decomposition/PROOF_DEBT.md` for the local gate audit. |
| `FieldExtension` | `FiniteType.localizationAtPrime_iff` | Compare the Cohen--Macaulay local rings at a prime of `K ⊗[k] S` and at its contraction to `S` under finite-type hypotheses. |
| `FieldExtension` | `FiniteType.localizationAtPrime_iff_of_liesOver` | Rewrite the contraction-form comparison along an explicit lies-over equality. |
| `FieldExtension` | `EssFiniteType.localizationAtPrime_iff` | Establish the same local comparison when the field extension is essentially of finite type and `S` is Noetherian. |
| `FieldExtension` | `EssFiniteType.localizationAtPrime_iff_of_liesOver` | Rewrite the essentially-finite-type comparison along an explicit lies-over equality. |
