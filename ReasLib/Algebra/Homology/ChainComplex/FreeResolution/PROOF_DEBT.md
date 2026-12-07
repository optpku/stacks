# Proof Debt: Bounded Free Resolutions

The support condition is owned separately by `ChainComplex.IsBoundedLE` in
`ChainComplex/Bounded`.  The bounded-resolution predicates below are explicit existential data
combining that condition with an augmentation.  Deferred declarations only transport the stated
bounded witness, so no free or finite-free resolution is chosen by `sorry`.

| Owner module | Proof unit | Required mathematical content |
| --- | --- | --- |
| `FreeResolution/Bounded` | `FreeResolution.HasLengthLE.of_le`, `zero_iff`, `tail`, `exists_freePresentation`, `succ_of_freePresentation`, `succ_iff` | Raise the explicit support bound, or unfold/splice the augmented free complex and use exactness of the augmentation. |
| `FreeResolution/Bounded` | `FiniteFreeResolution.HasLengthLE.of_le`, `zero_iff`, `forget`, `finite`, `tail`, `exists_finiteFreePresentation`, `succ_of_finiteFreePresentation`, `succ_iff` | Raise the explicit support bound, or forget/preserve termwise finiteness through the explicit bounded finite-free complex. |
| `FreeResolution/Bounded` | `FiniteFreeResolution.HasLengthLE.toModuleLength` | Unpack the bounded augmented complex recursively and forget its top-injectivity data to obtain `Module.HasLengthFiniteFreeResolution` at the same bound. |
| `FreeResolution/Bounded/Projective` | `FreeResolution.HasLengthLE.toProjectiveResolution`, `toCoordinate`, `hasProjectiveDimensionLE` | Forget freeness, then apply the canonical bounded projective-resolution bridge. |
| `FreeResolution/Bounded/Projective` | `ProjectiveResolution.HasLengthLE.toFreeResolution`, `toFiniteFreeResolution` | Reuse a chosen categorical resolution witness and transport its support bound and termwise free data back to the corresponding raw resolution predicate. |
| `FreeResolution/Bounded/Projective` | `FiniteFreeResolution.HasLengthLE.hasProjectiveDimensionLE` | Forget finite-term data and apply the bounded free-resolution projective-dimension bridge. |
| `FreeResolution/Bounded/LocalRing` | `FreeResolution.HasLengthLE.ofProjectiveResolution`, `iffProjectiveResolution`, `ofCoordinate`, `iffCoordinate`, `hasProjectiveDimensionLE_iff_hasLengthLE` | Replace canonical or coordinate projective terms by free terms over the local ring, then combine the canonical ModuleCat enough-projectives bridge with projective dimension. |
| `FreeResolution/Bounded/LocalRing` | `FiniteFreeResolution.HasLengthLE.ofFiniteProjectiveResolution`, `FiniteFreeResolution.hasProjectiveDimensionLE_iff_hasLengthLE` | Replace each bundled finite-projective term by a finite free term over the local ring, then combine with the Noetherian finite-projective-resolution criterion. |
