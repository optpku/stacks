# Chap22 API design memory: ringed-site tensor with an object

The ringed-site leaves are an application owner built on the generic DG
category and DG-module APIs.  They are reusable for sheaves of modules on any
ringed site, but they must not leak site-specific choices back into the core
ReasLib layer.

| Import leaf | Canonical owner and primary API | Action | Grade | Design memory and downstream use |
|---|---|---|---|---|
| `Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject` | `TensorWithObject.Complex`, `endDGA`, `Modules`, `Section` | promote | B | The input complex `K` is concrete data; `Complex`, its endomorphism DGA, and its module category are thin abbreviations over existing sheaf/module owners.  Keep the site and ringed-site parameters explicit only where they determine the carrier. | Import this leaf to obtain `TensorWithObject.Modules K` and section notation.  Do not recreate an endomorphism DGA or use raw sheaf sections as a replacement module. |
| `...TensorWithObject.Derived.Functor` | `tensorSourceFunctor`, `tensorSourceIso`, `HasTensorFunctor`, `hasTensorFunctor` | promote | B | The derived tensor source is a functor/definedness predicate, not a witness package.  The `HasTensorFunctor` instance should be globally inferable from the stated property. | Use `tensorSourceFunctor K` and its comparison/shift lemmas.  Avoid local derived-functor records and repeated `letI`. |
| `...TensorWithObject.Derived.Adjunction` | `hasUnderlyingRepresentableFunctor`, derived representable functor, and derived left/right-derived instances | promote | B | Representability is a Prop-valued gate; the functor and comparison transformation remain named data.  Keep the left/right derived distinction explicit. | Use the canonical derived representable functor and its adjunction API; do not select a model in a chapter theorem. |
| `...TensorWithObject.Derived.FullyFaithful` | `FullyFaithful.regularShifts` and compact-complex full-faithfulness theorem | promote | B | Full faithfulness is a property of the canonical derived tensor functor.  Regular shifts are a test family, not a new object model. | Apply the theorem through `tensorSourceFunctor`; preserve the compactness/K-flat assumptions as named hypotheses. |
| `...TensorWithObject.Derived.Hom.Cohomology` | source/target cohomology comparison transformations and `comparison_naturality` | keep_source | C | This degreewise layer binds the generic cohomology owners to the specific ringed-site comparison. Keep degree `n` explicit and avoid exposing internal model choices. | Use it only for the tagged comparison facade; new abstract arguments should enter through `Derived.Hom.comparison`. |
| `...TensorWithObject.Derived.Hom.Model` | `Hom.Model.source`, `target`, `targetModelIso`, and model comparison lemmas | keep_item_local | C | Property-P sources and K-injective targets are explicit computation data. The model is useful for proving the abstract comparison, but it should not become a mandatory downstream interface. | Use `Model.*` only when an explicit computation is required; never choose a resolution with public `Classical.choice`. |
| `...TensorWithObject.Triangulated` | `TargetHomotopy`, `shiftIso`, `homotopyFunctor`, `homotopyCommShiftIso` | promote | B | This leaf owns the reusable exact homotopy functor and its canonical shift compatibility for every complex on a ringed site. | Use `homotopyFunctor K` and its named shift/triangulated instances; do not reconstruct cocycle shift maps in Chap22. |

## Site-specific boundary

The ringed-site parameters are mathematical inputs, not ambient global
instances.  Conversely, module actions, category structure, and derived
definedness that are canonical for a fixed `K` should be supplied by instances
owned in these leaves.  A chapter-local `letI` is a design smell unless it pins
a genuinely noncanonical model for a proof.

Concrete sheaf complexes, endomorphism DGAs, and chosen resolution models are
data owners.  Only their compatibility and naturality laws are proof debt in
the statement stage.  No sheaf application leaf may import a Chap22 source
file.
