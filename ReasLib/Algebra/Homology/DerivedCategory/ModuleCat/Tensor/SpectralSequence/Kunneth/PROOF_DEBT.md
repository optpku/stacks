# Proof Debt: The bounded Kunneth spectral sequence

This leaf owns the bounded derived Kunneth spectral-sequence interface for tag `0H7Z`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `boundedDerivedTensorCohomology` | Names the common derived-tensor cohomology abutment as a transparent abbreviation. |
| `kunnethDerivedTensorPageTwo` | Makes the Tor direct-sum formula and the zero region `p > 0` explicit in one transparent page owner. |
| `ConvergesToDerivedTensorCohomology` | Keeps the filtered complex and abutment isomorphisms existential in `Prop`, so no convergence witness becomes public data. |
| `ConvergesToDerivedTensorCohomology.spec` | Gives a stable unfolding theorem for the convergence predicate. |
| `IsKunnethDerivedTensorSpectralSequence` | Bundles exactly boundedness, page-two identifications, and convergence. |
| `IsKunnethDerivedTensorSpectralSequence.spec` | Exposes the complete conjunction without requiring callers to unfold the predicate. |
| `IsKunnethDerivedTensorSpectralSequence.isBounded` | Projects boundedness for degeneration and vanishing arguments. |
| `IsKunnethDerivedTensorSpectralSequence.pageTwoIso` | Projects a bidegree identification under `Nonempty`, avoiding a chosen coherent isomorphism family. |
| `IsKunnethDerivedTensorSpectralSequence.converges` | Projects convergence without selecting its filtered complex. |
| `exists_kunnethDerivedTensorSpectralSequence` | States the source theorem as proposition-valued existence of a spectral sequence satisfying the reusable predicate. |

The inputs use `DerivedCategory.Bounded`, making both boundedness directions part of the object
type instead of extra witness parameters. Page coordinates remain integers while Tor degree uses
`Int.toNat (-p)`, so the indexing convention is visible. The ring structure is ambient and no
Noetherian or domain assumption is imposed.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/Kunneth.lean` have body
exactly `:= sorry`:

- `CategoryTheory.ConvergesToDerivedTensorCohomology.spec`;
- `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.spec`;
- `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.isBounded`;
- `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.pageTwoIso`;
- `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.converges`;
- `CategoryTheory.exists_kunnethDerivedTensorSpectralSequence`.

Every listed target is a proposition. The page and abutment abbreviations are explicit over
canonical Tor, homology, direct-sum, and derived-tensor owners; any `sorryAx` they inherit comes
from lower-level proposition-valued availability, not data selected here.
