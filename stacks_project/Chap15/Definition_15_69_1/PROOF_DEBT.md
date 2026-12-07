# Definition 15.69.1 integration

This file is a recall facade for abstract projective amplitude and its module specialization.  It
defines no chapter-local predicate, so the property lattice, isomorphism transport, and bundled
representatives all have one owner.

## Recalled API and design reason

| API | Why it is recalled |
| --- | --- |
| `CategoryTheory.HasFiniteProjectiveDimension` | Historical `D(R)` spelling of the finite-interval property in part (1). |
| `CategoryTheory.HasProjectiveAmplitudeIn` | Historical `D(R)` spelling of the fixed-interval property in part (2). |
| `DerivedCategory.HasProjectiveAmplitudeIn` | Shows that the canonical definition is not module-specific and works in every abelian category with a derived category. |
| `DerivedCategory.HasFiniteProjectiveDimension` | Exposes the corresponding abstract finite-interval property. |
| `CochainComplex.ProjectiveIn` | Bundles the exact support and termwise-projectivity data carried by a representative. |
| `CochainComplex.ProjectiveIn.of` | Constructs that bundle from explicit caller-supplied data, with no representative choice. |
| `CochainComplex.ProjectiveIn.of_obj` | Confirms that the constructor retains the supplied complex definitionally up to the named theorem. |
| `CochainComplex.ProjectiveIn.isKProjective` | Supplies the homotopy-theoretic property required to compute derived maps. |
| `CochainComplex.ProjectiveIn.toProjectiveMinus` | Forgets only the lower bound and reuses the standard bounded-above projective owner. |
| `hasProjectiveAmplitudeIn_iff_exists_representative` | Preserves the raw representative formula used by older proofs. |
| `hasProjectiveAmplitudeIn_iff_exists_bundled` | Provides the instance-friendly formulation for new proofs. |
| `hasFiniteProjectiveDimension_iff` | Recovers the source definition as existence of some integer interval. |

This facade has no theorem body, local instance, or data definition, hence no local proof or
concrete-data debt.
