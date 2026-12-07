# ReasLib owner and import guide

ReasLib provides reusable infrastructure for algebraic geometry and its applications. Mathlib
supplies the underlying mathematical categories and constructions; ReasLib adds domain interfaces
and comparisons. Stacks chapter files are consumers and numbered facades. Dependencies should
point from applications to ReasLib and from ReasLib to Mathlib.

Import the leaf that owns the object or map you need. The existing [full entrance](../ReasLib.lean),
[algebraic-geometry facade](AlgebraicGeometry.lean), and
[category-theory facade](CategoryTheory.lean) remain available for clients that need their exports.
The map below gives representative owners and concrete consumers; the declaration in the linked
source determines the precise universe levels and typeclass arguments. Paths in the tables are
relative to `ReasLib/`, except for explicitly marked `stacks_project/` chapter facades.

A construction, its geometric hypotheses, and a property of its output are separate API layers.
For example, a canonical comparison map need not be invertible. An explicit adjunction,
`IsRightAdjoint`, `HasLeftDerivedFunctor`, or representability input must be supplied or derived
from the appropriate theorem. Admitted proposition proofs are recorded separately from data;
tracing `choose`, `inv`, or `asIso` to its actual provider is necessary before judging a data path.

## Algebra, sites, and module data

| Owner leaf | Public objects and maps | Inputs and boundary | Typical caller |
| --- | --- | --- | --- |
| [`AlgebraicGeometry/RingedSite/Basic.lean`](AlgebraicGeometry/RingedSite/Basic.lean) | `RingedSite.category`, `RingedSite.ofRingSheaf`, `ofCommRingSheaf`, `ofCommAlgSheaf`; `RingedSite.Hom.id/comp`, `sheafPullback`, `sheafAdjunctionContinuous` | A category, Grothendieck topology, ring sheaf, and explicit `RingedSiteMap`; pullback additionally requires the displayed continuous pushforward to have `IsRightAdjoint`.  The `IsRightAdjoint` assumption is conditional infrastructure, not a construction for every map. | `AlgebraicGeometry/RingedSite/CommRing.lean`, `AlgebraicGeometry/RingedSite/Fibered/Inherited/Morphism.lean` |
| [`CategoryTheory/Sites/MorphismOfSites.lean`](CategoryTheory/Sites/MorphismOfSites.lean) | `IsMorphismOfSites`, `isMorphismOfSites_iff`, `IsMorphismOfSites.comp`, `toMorphismOfTopoiIn` | A site functor is oriented `C ⥤ D` while the site morphism is `(D,K) → (C,J)`.  The class contains continuity and representable flatness; the topos bridge also requires sheafification, left Kan extension, and finite-limit preservation. | `AlgebraicGeometry/RingedSite/TopologyComparison.lean`, `AlgebraicGeometry/RingedSite/Fibered/Inherited/Morphism.lean` |
| [`Algebra/Category/ModuleCat/Sheaf/RingedSite/DividedPowers.lean`](Algebra/Category/ModuleCat/Sheaf/RingedSite/DividedPowers.lean) | `DividedPowerIdealSheaf`, `DividedPowerIdealSheaf.of`, `dpow`, `dpowOnSections` | For a commutative ring sheaf `O` and ideal subobject `I`, supplies objectwise `DividedPowers` plus restriction naturality.  `dpowOnSections` is real data; the lemmas about it are Prop obligations. | `stacks_project/Chap60/Definition_60_7_1.lean`, crystalline scheme leaves |
| [`AlgebraicGeometry/RingedSpace/Module/Definition.lean`](AlgebraicGeometry/RingedSpace/Module/Definition.lean) | `RingedSpace.Modules`, `PresheafModules`, stalk module functor/maps, `RingedSpace.Hom.pullback/pushforward` | Specializes `SheafOfModules` to a ringed space.  It reuses Mathlib pullback and stalk constructions; no scheme or finiteness assumption is built into the category. | ringed-space module cohomology, scheme-module specializations, open-subspace callers |
| [`AlgebraicGeometry/RingedSite/Module/Pullback.lean`](AlgebraicGeometry/RingedSite/Module/Pullback.lean) | `RingedSite.Hom.modulePullback` | Uses continuity and the explicit structure-sheaf map of a ringed-site morphism and requires `(f.modulePushforward).IsRightAdjoint`.  This is the module-valued inverse image, separate from its derived functor and from any flatness theorem. | [`AlgebraicGeometry/RingedSite/Module/Derived/Basic.lean`](AlgebraicGeometry/RingedSite/Module/Derived/Basic.lean) |
| [`Algebra/Category/ModuleCat/Sheaf/RingedSite/Cohomology.lean`](Algebra/Category/ModuleCat/Sheaf/RingedSite/Cohomology.lean) | `cohomologyPresheafFunctor`, `cohomologyPresheaf`, `cohomologyAtObjectFunctor` | The module-sheaf inclusion is right-derived.  Comparison to additive cohomology additionally asks for `HasWeakSheafify`, `HasSheafify`, `HasExt`, and `WEqualsLocallyBijective` for the additive sheaf category; these are comparison assumptions, separate from the object-level functor. | ringed-site derived cohomology and module-global-sections leaves |

## Categories, descent, and derived constructions

| Owner leaf | Public objects and maps | Inputs and boundary | Typical caller |
| --- | --- | --- | --- |
| [`CategoryTheory/Sites/Descent/AbsoluteGlueing.lean`](CategoryTheory/Sites/Descent/AbsoluteGlueing.lean) | `GrothendieckTopology.AbsoluteGlueing`, `FromSheaf.functor`, `ToSheaf.functor`, `AbsoluteGlueing.sheafEquivalence` | A family of sheaves on slice sites, transition isomorphisms, identity and cocycle laws.  Reconstruction uses terminal sections and a sheaf proof; coherence and equivalence proofs remain Prop debt. | chapter facade [`stacks_project/Chap07/Lemma_7_26_6.lean`](../stacks_project/Chap07/Lemma_7_26_6.lean), which references these declarations |
| [`CategoryTheory/Adjunction/BaseChange.lean`](CategoryTheory/Adjunction/BaseChange.lean) | `derivedBaseChangeMap`, `DerivedBaseChange.map`, `app`, `IsMapAt` | Requires two explicit adjunctions and an explicit square isomorphism relating their left adjoints.  The map is the canonical Mathlib mate; `IsMapAt` records its transpose equation and does not assert that an arbitrary square is invertible. | `AlgebraicGeometry/RingedSite/Module/Derived/BaseChange.lean` and composition variants |
| [`CategoryTheory/DerivedCategory/CohomologyIn/Basic.lean`](CategoryTheory/DerivedCategory/CohomologyIn/Basic.lean) | `DerivedCategory.cohomologyIn`, `DerivedCategory.CohomologyIn`, `mem_iff`, `homology_mem` | Requires an abelian category with a derived category and an `ObjectProperty`; closure and bounded variants are separate leaves. | `CategoryTheory/DerivedCategory/Bounded/CohomologyIn.lean`, `AlgebraicGeometry/RingedSite/Module/Derived/CohomologyIn.lean` |
| [`AlgebraicGeometry/RingedSite/Module/Derived/Basic.lean`](AlgebraicGeometry/RingedSite/Module/Derived/Basic.lean) | `ModuleDerived`, `ModuleHomotopy`, `ModuleQis`, `moduleLocalization`, `modulePushforwardDerived`, `modulePullbackDerived` | Uses the standard Mathlib derived category for module sheaves.  Pushforward requires a `HasRightDerivedFunctor` witness; a separate theorem supplies it from a Grothendieck-abelian source. Pullback requires the module pushforward to be a right adjoint and a `HasLeftDerivedFunctor` witness. Both also retain the displayed universe bounds. | ringed-site derived base change, adjunction, and cohomology leaves |
| [`CategoryTheory/Monoidal/Invertible.lean`](CategoryTheory/Monoidal/Invertible.lean) | `MonoidalCategory.isInvertibleObject`, `tfae`, `inverse`, `tensorInverseIso`, `inverseTensorIso` | Any monoidal category; invertibility means tensoring is an equivalence.  The chosen inverse is constructed only under that property.  Braiding is required only for the one-sided inverse criterion. | module-sheaf perfect/invertible leaves and Picard owners |
| [`CategoryTheory/Monoidal/InvertibleQuotient.lean`](CategoryTheory/Monoidal/InvertibleQuotient.lean) | `InvertibleQuotient`, `precomposeIso`, `equivOfIso` | Stores a target object, its invertibility proof, an epimorphic quotient map, and source-isomorphism transport.  It does not construct a quotient or an invertible target from existence alone. | scheme-module invertible-quotient and conormal leaves |
| [`CategoryTheory/Monoidal/Picard.lean`](CategoryTheory/Monoidal/Picard.lean) | `MonoidalCategory.PicardGroup`, `PicardGroup.mk`, `repr`, `reprMkIso`, `map` | The group is units of the monoid on the skeleton; a braided monoidal category gives `AddCommGroup`.  Representatives use the skeleton equivalence and are canonical up to its comparison isomorphisms. | [`AlgebraicGeometry/Scheme/Module/Picard.lean`](AlgebraicGeometry/Scheme/Module/Picard.lean), Picard pullback adapters |

## Schemes and cohomology

| Owner leaf | Public objects and maps | Inputs and boundary | Typical caller |
| --- | --- | --- | --- |
| [`AlgebraicGeometry/Scheme/Morphism/Etale/Basic.lean`](AlgebraicGeometry/Scheme/Morphism/Etale/Basic.lean) | `Scheme.Hom.EtaleAt`, `etaleAt_iff_exists_affineOpen`, `etale_iff_forall_etaleAt` | A scheme morphism and a source point; the local predicate uses affine neighborhoods and the induced coordinate-ring map.  The global equivalence is a Prop and does not construct an étale morphism. | [`AlgebraicGeometry/Scheme/Morphism/Etale/StandardEtale.lean`](AlgebraicGeometry/Scheme/Morphism/Etale/StandardEtale.lean) |
| [`AlgebraicGeometry/Scheme/Module/Cohomology.lean`](AlgebraicGeometry/Scheme/Module/Cohomology.lean) | `Scheme.Modules.moduleCohomologyAtOpen`, `cohomologyFunctor`, `cohomology` | Inherits injective resolutions from the underlying ringed space.  The result is a module over the section ring; forgetting that structure is a separate comparison theorem with sheafification/Ext assumptions. | scheme module derived and quasicoherent cohomology leaves |
| [`AlgebraicGeometry/Scheme/Module/Picard.lean`](AlgebraicGeometry/Scheme/Module/Picard.lean) | `Scheme.PicardGroup`, `Scheme.Modules.picardClass`, `Scheme.PicardGroup.repr`, `picardClass_eq_iff` | Thin scheme specialization of the generic monoidal Picard owner; invertibility is a typeclass on the module.  Pullback and representability belong to their dedicated leaves. | `AlgebraicGeometry/Scheme/Module/Picard/Pullback.lean`, blowup and relative Picard consumers |

## Divided powers and crystalline geometry

| Owner leaf | Public objects and maps | Inputs and boundary | Typical caller |
| --- | --- | --- | --- |
| [`AlgebraicGeometry/Crystalline/Base.lean`](AlgebraicGeometry/Crystalline/Base.lean) | `Scheme.Crystalline.Base`, `Base.of`, `Base.spec`, `Base.withSource` | Prime `p` with `Fact p.Prime`; a scheme, quasi-coherent ideal, sectionwise divided powers with restriction compatibility, a map to `Spec (ULift (Int.LocalizationAtPrime p))`, a source scheme, an explicit `sourceToClosed : source ⟶ ideal.subscheme`, and local `p`-nilpotence. | crystalline site/functoriality and cohomology leaves |
| [`AlgebraicGeometry/Crystalline/Object.lean`](AlgebraicGeometry/Crystalline/Object.lean) | `CrystallineObject`, `CrystallineObject.Hom`, `CRIS`, `CrystallineObject.of`, `trivialCrystallineObject`, `crystallineForgetful` | Explicit source-over-`X`, thickening, inclusion, defining ideal, divided powers, compatibility, thickening laws, kernel equality, and commutative structure square.  `CRIS` packages these objects; `RelativeCRIS` further requires compatibility with the base divided powers. `crystallineForgetful` has domain `RelativeCRIS`. Constructors supply geometric data, while their compatibility and category-law proofs may be deferred. | `AlgebraicGeometry/Crystalline/FirstOrder.lean`, `AlgebraicGeometry/Crystalline/Functoriality.lean`, crystalline site adapters |
| [`AlgebraicGeometry/Crystalline/DividedPowers.lean`](AlgebraicGeometry/Crystalline/DividedPowers.lean) | `CrystallineObject.dividedPowerScheme`, `Scheme.Crystalline.Base.dividedPowerScheme`, `Evaluation.targetToBase` | Repackages the actual ideal and sectionwise divided powers into `DividedPowerScheme`; the evaluation map requires a small crystalline-site object.  Quasi-coherence and ideal-compatibility proofs remain explicit obligations. | crystalline pushforward evaluation and structure-morphism consumers |

## Choosing an import

For site-level maps use [MorphismOfSites](CategoryTheory/Sites/MorphismOfSites.lean) and
[RingedSiteMap](CategoryTheory/Sites/Ringed/Map.lean). The latter stores a base functor and an
actual structure-sheaf morphism; identity and composition use these data. For a topos-level
adjunction use [MorphismOfTopoiIn](CategoryTheory/Sites/Topos/Morphism.lean); the
[continuous-functor bridge](CategoryTheory/Sites/Topos/Continuous.lean) additionally needs the
stated sheafification, Kan-extension, and finite-limit-preservation inputs.

The following project-import measurements use the source snapshot of 2026-10-23. Transitive
counts exclude the entry module itself and external packages such as Mathlib. They measure
reachability, not elapsed build time or correctness.

| Entry | Direct project imports | Transitive project imports |
| --- | ---: | ---: |
| `ReasLib.AlgebraicGeometry` | 282 | 1928 |
| `ReasLib.CategoryTheory` | 846 | 4462 |
| `ReasLib.AlgebraicGeometry.RingedSite.Basic` | 3 | 7 |
| `ReasLib.CategoryTheory.Sites.MorphismOfSites` | 1 | 3 |
| `ReasLib.CategoryTheory.Sites.Ringed.Map` | 1 | 4 |
| `ReasLib.Algebra.Category.Ring.Sheaf` | 1 | 1 |

All six listed closures have no unresolved project imports in this snapshot. The full project
graph also contains three unresolved chapter imports outside these closures:

- `stacks_project/Chap46/Lemma_46_7_1.lean` → `stacks_project.Chap46.Lemma_46_6_2_Quotient`.
- `stacks_project/Chap51/.Lemma_51_20_2_Probe.lean` → `stacks_project.Chap51.Lemma_51_20_2_ResolutionClass`.
- `stacks_project/Chap54/Lemma_54_2_4_Probe.lean` → `stacks_project.Chap54.Lemma_54_2_4_Trace`.

When measuring a changed dependency tree, normalize quoted Lean module components, include
multiline and `public import` directives, and report unresolved edges separately. Use the same
source snapshot for forward imports, reverse callers, and validation. Do not select an import
solely to meet a numerical threshold.

## Usage recipes

### Present a commutative ringed site

With `J : GrothendieckTopology C`, a sheaf `O : Sheaf J CommRingCat.{w}`, and
`J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})`,
`RingedSite.ofCommRingSheaf J O` uses the canonical
[ring-sheaf conversion](Algebra/Category/Ring/Sheaf.lean). Its result has type
`RingedSite.{u, v, w}` when `C : Type u` and `[Category.{v} C]`.
`ofCommSheafMax` handles values in `CommRingCat.{max u v}` using the limit-preservation instance.
For a sheaf of commutative `R`-algebras, `ofCommAlgSheaf` uses both forgetful sheaf-composition
instances. Keep that original algebra sheaf when a coefficient action is needed: the underlying
ringed-site projection alone does not supply an `R`-linear structure on every later construction.

The `coefficientSite` and `baseChangeHom` constructions in
[RingedSpace/DeRham/Map](AlgebraicGeometry/RingedSpace/DeRham/Map.lean) use this presentation
before constructing module pushforward.

### Construct a Beck–Chevalley comparison

[BeckChevalley](CategoryTheory/Sites/BeckChevalley.lean) owns
`CatCommSq.BeckChevalley.comparison J' J K' K sq`. It takes an explicit square and the
leaf's continuity, cocontinuity, pointwise right Kan-extension and weak-sheafification instances.
The map goes from cocontinuous pushforward followed by continuous restriction to continuous
restriction followed by cocontinuous pushforward. Finality or Guitart-exactness criteria establish
`IsIso` for this specified map with their additional hypotheses.

[RingedSquare](AlgebraicGeometry/AlgebraicStack/Sites/RingedSquare.lean) uses these comparisons.
The [module lift](AlgebraicGeometry/RingedSite/Module/BaseChange/OfSites.lean) also needs explicit
module square data and the underlying-sheaf comparison isomorphisms; a bare site square does not
supply those linear maps. The categorical mate construction is Mathlib's
`CategoryTheory.mateEquiv`.

### Form a relative de Rham complex

For commutative ring sheaves `O₁`, `O₂` valued in `CommRingCat.{max u v}` and `φ : O₁ ⟶ O₂`,
[RingedSite/DeRham](Algebra/Category/ModuleCat/Sheaf/RingedSite/DeRham.lean) provides
`SheafOfModules.RingedSite.DeRham.form φ p`, `term φ p`, `d φ p`, and `complex φ`.
The inputs include `HasSheafCompose` for the forgetful functor to rings,
`HasWeakSheafify J AddCommGrpCat.{max u v}`, and
`J.WEqualsLocallyBijective AddCommGrpCat.{max u v}`.

The form is an `O₂`-module sheaf. Restriction of scalars gives the `O₁`-module term, and module
sheafification transports the sectionwise differential. `d_sq` is the separate complex-law
statement. For a commutative square use the [map leaf](Algebra/Category/ModuleCat/Sheaf/RingedSite/DeRham/Map.lean),
which keeps scalar-restriction comparison and composition coherence explicit.
[RingedSpace/DeRham/Map](AlgebraicGeometry/RingedSpace/DeRham/Map.lean) is an operational client.

### Work with the algebraic de Rham presentation

For commutative rings `A`, `B` in one universe and `[Algebra A B]`,
[Kaehler/DeRham](RingTheory/Kaehler/DeRham.lean) supplies
`KaehlerDifferential.DeRham.complex A B`. The degree-`p` form module is the quotient of a free
module on tuples `(b₀, b : Fin p → B)` by the kernel of evaluation in the exterior power.
`toExterior` is the evaluation map on this quotient; `toExterior_bijective` is its identification
property. The differential is constructed separately, with `d_basic` and `d_sq` expressing its
laws. Construction requires no smoothness or properness assumption.

The affine consumer [Scheme/DeRham/Affine](AlgebraicGeometry/Scheme/DeRham/Affine.lean) uses
`CommRingCat.DeRham.complex f` for `f : R ⟶ A` and compares its derived object with derived global
sections. Mathlib owns Kähler differentials and exterior powers; this ReasLib leaf owns the
relative complex presentation.

### Use proper coherent Euler characteristic

For a field `k`, a proper morphism `f : X ⟶ Spec (CommRingCat.of k)`, and a coherent module `F`,
[EulerCharacteristic](AlgebraicGeometry/Scheme/Module/Cohomology/EulerCharacteristic.lean)
provides `AlgebraicGeometry.Scheme.Hom.eulerCharacteristic f F : ℤ`. It applies Mathlib's
`GradedObject.eulerChar` to the cohomology objects. `eulerCharacteristic_def` expresses it as a
signed `finsum` of their finranks; short-exact additivity requires coherence of all three terms.
Unfolding a totalized `finsum` or `finrank` does not itself prove finite support or finite dimension.

The [proper-cohomology leaf](AlgebraicGeometry/Scheme/Module/Cohomology/Proper.lean) provides
finiteness over a Noetherian affine base with its displayed sheaf/Ext assumptions. The
[genus consumer](AlgebraicGeometry/Scheme/OverField/Genus.lean) uses Euler characteristic to
define arithmetic genus; geometric genus has its own differential-form and smoothness inputs.

## Development and validation

Keep data in a canonical mathematical owner and expose geometric specializations through thin
interfaces. Preserve valid public names or provide comparison maps when a model changes.
Separate ordinary law proofs from existence or invertibility certificates that are used to select
data. ReasLib files must not import chapter or application implementations.

For a mathematical change, inspect exact declaration types, providers, and operational callers.
Validate the changed leaves and affected direct consumers using the project's shared checker on
matching source and build artifacts. Classify baseline failures separately. Inspect `#check @decl`
for inferred assumptions and `#print axioms decl` for dependencies, then trace the relevant data
construction; neither command alone is a semantic audit or an operational consumer test.

For edits to this guide, check links, declaration names, assumptions, and example consistency.
Owner declarations and selected representative caller ranges were checked against the dated
source snapshot. Broader caller coverage and fresh elaboration of the usage probe remain pending.
Do not interpret this index or an import count as a full-library build or descendant audit.
