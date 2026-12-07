# API Rationale: Equation 15.74.0.2

| Recalled API | Design reason |
|---|---|
| `InternalHom.RHom.Cohomology.linearEquiv` | Gives the degreewise cohomology-to-derived-Hom equivalence in the element-level form stated by the source. |
| `InternalHom.RHom.Cohomology.iso` | Bundles the comparison into a functor-level isomorphism and preserves simultaneous functoriality. |
| `InternalHom.RHom.Cohomology.iso_natural_source` | Records naturality in the first derived-Hom argument without duplicating a component proof. |
| `InternalHom.RHom.Cohomology.iso_natural_target` | Records naturality in the second argument for downstream diagrammatic uses. |

The chapter is a recall facade.  The RHom model and comparison maps are explicit owner data; this
file adds no local model, instance, notation, or proof debt.
