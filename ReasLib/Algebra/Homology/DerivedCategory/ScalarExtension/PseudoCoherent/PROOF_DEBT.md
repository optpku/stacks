# Pseudo-coherence under scalar extension: API design and proof debt

## API design

The public owners use explicit ring homomorphisms and the canonical derived or ordinary extension
functors.  They expose only pseudo-coherence properties: no complex model, finite free
approximation, derived comparison, or descent witness is selected as public data.  The
`FaithfullyFlat` and `Module` leaves isolate descent and degree-zero specialization from the core
extension theorem.

| Owner API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent.extension` | Uses an explicit ring homomorphism and canonical derived extension, preserving the same cutoff. |
| `DerivedCategory.IsPseudoCoherent.extension` | Provides the all-cutoff companion without exposing a model choice. |
| `DerivedCategory.IsPseudoCoherent.extension_iff` | Isolates reflection along a surjective map from ordinary preservation, so the stronger hypothesis appears only where needed. |
| `ModuleCat.IsMPseudoCoherent.extension_of_flat` | Specializes to degree-zero modules only when flatness identifies ordinary and derived extension. |
| `ModuleCat.IsPseudoCoherent.extension_of_flat` | Supplies the all-cutoff degree-zero companion. |
| `IsMPseudoCoherent.of_faithfullyFlat`, `IsPseudoCoherent.of_faithfullyFlat` | State descent separately from preservation; faithful flatness remains explicit theorem evidence. |
| `extension_iff_of_faithfullyFlat` in both namespaces | Packages preservation and descent into the ergonomic two-way criterion without duplicating either proof owner. |

## Exact proof-unit manifest

Every declaration below is proposition-valued and has body exactly `:= sorry`.

| Owner module | Declaration | Required mathematical content |
| --- | --- | --- |
| `PseudoCoherent` | `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extension` | Extend a finite free approximation termwise and compare it with derived scalar extension. |
| `PseudoCoherent` | `CategoryTheory.DerivedCategory.IsPseudoCoherent.extension` | Apply the `m`-pseudo-coherent extension result in every degree. |
| `PseudoCoherent` | `CategoryTheory.DerivedCategory.IsPseudoCoherent.extension_iff` | Reflect pseudo-coherence across a surjective nilpotent thickening by nilpotent devissage. |
| `PseudoCoherent/FaithfullyFlat` | `CategoryTheory.DerivedCategory.IsMPseudoCoherent.of_faithfullyFlat` | Descend vanishing and finite presentation, then build finite free approximations by induction. |
| `PseudoCoherent/FaithfullyFlat` | `CategoryTheory.DerivedCategory.IsMPseudoCoherent.extension_iff_of_faithfullyFlat` | Combine faithfully flat descent with scalar-extension preservation. |
| `PseudoCoherent/FaithfullyFlat` | `CategoryTheory.DerivedCategory.IsPseudoCoherent.of_faithfullyFlat` | Apply `m`-pseudo-coherent descent in every degree. |
| `PseudoCoherent/FaithfullyFlat` | `CategoryTheory.DerivedCategory.IsPseudoCoherent.extension_iff_of_faithfullyFlat` | Combine pseudo-coherent descent with scalar-extension preservation. |
| `PseudoCoherent/Module` | `CategoryTheory.ModuleCat.IsMPseudoCoherent.extension_of_flat` | Compare ordinary and derived extension of a degree-zero module along a flat map. |
| `PseudoCoherent/Module` | `CategoryTheory.ModuleCat.IsPseudoCoherent.extension_of_flat` | Use the same flat comparison for pseudo-coherence. |

All finite free approximations, cones, quotient filtrations, and comparison isomorphisms are
proof-local witnesses.  No declaration in this manifest introduces unresolved non-Prop data.
