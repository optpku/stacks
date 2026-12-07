# API Rationale: Lemma 15.84.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.RHom.FiniteTorModel.nonempty` | Produces the complete finite-Tor witness package while keeping representative choice existential. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_internalHom_model` | Predicate-facing alias for callers starting from pseudo-coherence and finite Tor dimension. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_finiteFree_model` | Independent finite-free source-model producer reused beyond internal Hom. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.isPseudoCoherent` | Projection of the pseudo-coherence component of relative perfectness. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.hasFiniteTorDimensionOver` | Projection of the base-relative finite Tor-dimension component. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.exists_flat_finitePresentation_model` | Relatively flat finitely presented target-model producer. |
| `CategoryTheory.CochainComplex.HomComplex.plus` | Sharp bounded-below support result for a Hom complex from bounded model data. |
| `CategoryTheory.CochainComplex.HomComplex.isTermwiseFlatOver` | Degreewise relative-flatness criterion for the fixed Hom-complex model. |
| `CategoryTheory.HomologicalComplex.isTermwiseFlat_restrictScalarsAlong_iff` | Restriction-of-scalars bridge that keeps relative flatness independent of the Hom-complex construction. |
| `CategoryTheory.CochainComplex.HomComplex.isTermwiseFinitePresentation` | Degreewise finite-presentation criterion for the Hom model. |
| `CategoryTheory.CochainComplex.ProjectiveMinus.representsRHom_of_models` | Canonical fixed-model computation of derived internal Hom from a projective-minus source. |
| `CategoryTheory.HomologicalComplex.IsTermwiseFiniteProjective.of_finiteFree` | Converts finite-free model evidence to the projectivity interface consumed by RHom comparison. |
| `CategoryTheory.CochainComplex.HomComplex.Pushout.Tensor.plus` | Tensor-pushout specialization of the Hom-complex support bound. |
| `CategoryTheory.CochainComplex.HomComplex.Pushout.Tensor.isTermwiseFlatOver` | Tensor-pushout specialization of relative flatness. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.FiniteTorModel.baseChange` | Base-changes the full finite-Tor witness package coherently. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.PerfectModel.baseChange` | Finite-presentation refinement of the model-level base-change package. |
| `CategoryTheory.CochainComplex.HomComplex.Pushout.Tensor.representsRHom_of_finiteFree` | Direct RHom computation after pushout for a finite-free source model. |
| `CategoryTheory.CochainComplex.HomComplex.Pushout.Tensor.representsRHom_of_bounded` | Bounded-model variant when finite freeness is supplied through the reusable model interface. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.PerfectModel.nonempty` | Produces common finite-presentation witnesses for the perfect-over case without selecting them globally. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.FinitePresentation.exists_internalHom_model` | Source-faithful finite-presentation specialization of the perfect model producer. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.exists_internalHom_model` | Weaker predicate-facing producer that omits the redundant presentation hypothesis. |
| `CategoryTheory.ModuleCat.Pushout.Tensor.algebraBaseChange` | Canonical algebra homomorphism into the tensor-product pushout used by every comparison. |
| `CategoryTheory.ModuleCat.Pushout.Tensor.cochainIso` | Concrete cochain-level scalar-extension isomorphism, named separately from its RHom property. |
| `CategoryTheory.ModuleCat.derivedExtensionOfScalars` | Canonical derived scalar-extension functor used as the target object owner. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.iff_exists_flat_finitePresentation_model` | Recognition theorem connecting the model package back to intrinsic relative perfectness. |

The API deliberately separates witness producers, fixed-model consumers, and pushout comparison
data.  All representative existence remains Prop-valued; no internal-Hom model or algebra
structure is selected from a `sorry` or installed through a chapter-local instance.
