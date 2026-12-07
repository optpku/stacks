# Homology Infrastructure

The `Algebra/Homology` subtree is organized by the mathematical layer where an API is reusable.

- `ComplexShape.lean` exposes incoming and outgoing indices as typeclass wrappers around
  Mathlib's `Relator.RightTotal` and `Relator.LeftTotal`, with symmetric canonical predecessor,
  successor, opposite-shape, general `up'`/`down'` instances, and explicit standard `up`/`down`
  typeclass entry points.
- `DifferentialGradedAlgebra.lean` owns the neutral chain and cochain differential graded
  algebra structures, their homogeneous-component accessors, and elementary chain-DGA maps.
- `ChainGradedAlgebra.lean` and its `Hom`, `Derivation`, and `Predifferential` leaves own the
  external `ℤ`-graded algebra API used by homogeneous maps of arbitrary degree. In particular,
  predifferentials do not carry a square-zero assumption, and their square is explicit degree
  `-2` derivation data.
- `DifferentialGradedAlgebra/Category.lean` installs the canonical category of chain DGAs, while
  `DifferentialGradedAlgebra/Predifferential.lean` gives the functor to chain-graded algebras and
  identifies the chain differential with its square-zero predifferential.
- `DifferentialGradedAlgebra/Commutative.lean` adds Koszul-sign commutativity and strict
  commutativity for cochain DGAs, together with the homogeneous swap and odd-square APIs.
- `DifferentialGradedAlgebra/Commutative/Category.lean` bundles strictly commutative chain DGAs
  without changing their morphism owner. `DifferentialGradedAlgebra/HomologyAlgebra/Functor.lean`
  is the canonical nonnegative graded homology functor on that category.
- `DifferentialGradedAlgebra/HomologyZero.lean` exposes canonical `H₀` as an ordinary algebra and
  its functorial map. Its degree-zero algebra structure is owned independently by
  `DirectSum/NonnegGradedAlgebra/DegreeZero.lean`.
- `DifferentialGradedAlgebra/HomologyAlgebra/Representative.lean` owns explicit normalized cycle
  representatives, their class/specification API, and finite-support assembly of even homology
  classes. Consumers define concrete operations from this owner rather than selecting witnesses
  from deferred existence theorems.
- `DifferentialGradedAlgebra/CycleMultiplication.lean` owns the chain endomorphism given by right
  multiplication by a degree-zero cycle. It accepts either raw closed data or a bundled cycle and
  owns the cycle's homology class and its multiplication endomorphism in every nonnegative degree.
  Under strict graded commutativity it identifies the induced chain map on homology with that
  multiplication endomorphism.
- `DifferentialGradedAlgebra/Semilinear.lean` owns DGA maps semilinear over an explicit ring map;
  `DifferentialGradedAlgebra/RestrictScalars.lean` owns the corresponding restricted DGA and the
  conversion from a semilinear map to an ordinary DGA map into it. Neither construction relies on
  ambient local instances.
- `DifferentialGradedAlgebra/Augmentation/NatRestriction.lean` owns restriction of augmentations
  along the canonical natural-number-compatible scalar map, including chain-map and `H₀`
  computation bridges.
- `CochainDGAlgebra/Hom/Basic.lean` owns cochain-DGA maps and the category structure, independently
  of differential graded modules.
- `DifferentialGradedModule/Basic.lean` owns transport of degree-indexed linear maps and the small
  integer-index normalization API.  `DifferentialGradedModule/Module.lean` owns right DG modules
  and their ordinary category.  `DifferentialGradedModule/Shift.lean` owns integer shifts,
  shifted morphisms, and the object/map computation rules.
- `CochainComplex/` contains chain-level boundedness, filtrations, resolutions, and K-flatness.
  `CochainComplex/HomologyMap/Bounds.lean` owns the independent `IsIsoAbove` and `IsEpiAt`
  conditions on the cohomology maps induced by a cochain map.
  `CochainComplex/MappingCone/Bounded.lean` owns the bounded-below and bounded-above facts for
  identity mapping cones, independently of either factorization orientation.
  `CochainComplex/MappingCone/Homology.lean` converts the two bounded cohomology-map conditions
  into mapping-cone cohomology vanishing, independently of any lifting application.
  `CochainComplex/MappingCone/SplitMonoFactorization.lean` owns the canonical factorization
  `K ⟶ L ⊞ mappingCone (𝟙 K) ⟶ mappingCone α`: its functorial middle-object map, explicit
  degreewise retraction and cone section, split short complex, target deformation retract, and
  boundedness API are available without importing a chapter facade.
  `CochainComplex/MappingCone/SplitEpiFactorization.lean` is the dual mapping-cocone owner:
  `K ⊞ mappingCocone (𝟙 L) ⟶ L` comes with the explicit shifted identity-cocone map, source
  projection/section, identity and composition laws, naturality, contraction, homotopy
  equivalence, and boundedness API.
  `CochainComplex/Admissible.lean` specializes graded-forgetful admissibility to cochain
  complexes, while `HomologicalComplex/Admissible.lean` owns the shape-independent form.
  `CochainComplex/Strictification.lean` owns termwise-split and admissible strictification of
  homotopy-commutative squares. `CochainComplex/Cokernel.lean` owns incoming-differential
  cokernels, their induced maps, and monicity on those cokernels.
  `CochainComplex/Filtration/SemiFree.lean` owns semi-free filtrations, conversion from a
  standard colimit presentation, and termwise splitting of filtration steps.
  `CochainComplex/Filtration/SemiFree/Telescope.lean` adds telescope admissibility; the generic
  filtration data remains in `CategoryTheory/Filtration`.
  `CochainComplex/TwoPeriodic.lean` owns the explicit two-periodic endomorphism datum and its
  canonical realization as a cochain complex.
- `HomologicalComplex/Biproduct.lean` registers the canonical pointwise binary-biproduct
  construction for homological complexes of every shape; nested and double complexes inherit it
  without source-local instances.
- `Algebra/Category/ModuleCat/Filtration/HomologicalComplex.lean` packages antitone submodule
  families and filtration-preserving differentials into genuine filtered homological complexes.
  It owns stage restrictions, maps, identity/composition laws, and the underlying-complex bridge;
  object-level submodule filtrations are owned neutrally by
  `Algebra/Category/ModuleCat/Filtration/DifferentialObject.lean`.
- `HomologicalComplex/Colimit.lean` owns the shape-independent comparison between a colimit of
  homology objects and homology of a colimit.  It registers preservation under exact colimits,
  exposes both leg formulas for the canonical comparison isomorphism, and gives the generic
  mapped-cocone criterion for a colimit comparison to be a quasi-isomorphism.
- `HomologicalComplex/Products.lean` owns the canonical `Pi.lift` comparison from homology of a
  termwise product to the product of homology objects, its projection formula, and invertibility
  under exact products, uniformly for every complex shape and product index type.
- `HomologicalComplex/ObjectProperty.lean` owns the shape-independent `termsIn` lift of an
  arbitrary object property, its full subcategory, term accessor, and isomorphism closure.
  `HomologicalComplex/ObjectProperty/Resolution.lean` specializes the neutral
  `ObjectProperty.RightResolution` and `ObjectProperty.LeftResolution` owners to termwise
  quasi-isomorphic models of an arbitrary complex shape.  The underlying model functors and
  natural comparison transformations remain in
  `CategoryTheory/ObjectProperty/Localization/Resolution/{Right,Left}.lean`.
  `HomologicalComplex/Termwise/Regular.lean` is the lightweight semiring-level owner for
  termwise regular scalar actions. `HomologicalComplex/Termwise.lean` adds the heavier free,
  finite, and finite-free predicates, their canonical degreewise instances and projectivity API,
  and the Noetherian-homology layer. Chain and cochain complexes expose only thin specializations.
  `ChainComplex/FreeResolution.lean` specializes them to free and finite free resolutions of a
  module, with direct accessors and the comparison to mathlib's
  `CategoryTheory.ProjectiveResolution`.
- `HomologicalComplex/ModIdeal.lean` owns the explicit termwise quotient complex, quotient
  functor, natural projection, and its natural isomorphism with scalar extension.
  `ModIdeal/Change.lean` owns functorial change along an inclusion of ideals, while
  `ModIdeal/Homology.lean` owns the `ModIdeal.Homology` restriction/descent equivalence and its
  identity, composition, zero, and addition laws.
- `HomologicalComplex/Bockstein.lean` owns the principal-square quotient row and integral scalar
  row, their functors and natural factorization, the shape-general Bockstein operator and
  homological complex, and `Bockstein.CyclesLift`. Its canonical operator is rooted in the
  integral connecting map; the square-quotient row supplies the cycle-lifting characterization.
- `HomologicalComplex/ScalarPresentation.lean` owns the shape-independent presentation
  `x ↦ (f • x, d i j x)`, its finite quotient, strict-isomorphism transport, and the associated
  Fitting ideal under minimal termwise finiteness assumptions. The consecutive-degree Int and
  Nat specializations, notation, and the extension-by-zero comparison live in
  `CochainComplex/BerthelotOgus/Eta/{Int/,}DeterminantalIdeal.lean`; no determinantal datum is
  defined through a chapter-private instance. The integer specialization separates its finite
  alternating-rank invariant, derived-isomorphism theorem, and prime-local power theorem into the
  `Int/{AlternatingRank,DerivedInvariance,LocalPower}` leaves, so clients import only the layer
  they use.
- `CochainComplex/BerthelotOgus/Eta.lean` and `Eta/Int.lean` own respectively the nonnegative
  visible-power and integer-indexed divided-differential eta models. The integer model exposes
  degree-local division plus a functor on its termwise regular domain. `Eta/Pair.lean` separates
  unreduced `Nat.Pair` data from `Nat.Reduction.Pair`, and the integer reduced pair lives in
  `Int.Reduction.Pair`.
- `CochainComplex/WellOrderedLimit.lean` owns the acyclicity criterion for limits of
  well-order-indexed acyclic complexes whose predecessor-limit comparisons are epimorphisms;
  the underlying comparison data remains in the category-theory layer.
- `CochainComplex/KInjective/Adjunction.lean` owns preservation of K-injectivity by a right
  adjoint whose left adjoint is exact.  The instance-free homological-complex map and its
  computation bridge live in `CategoryTheory/Adjunction/HomologicalComplex.lean`.
- `CochainComplex/CohomologicalDimension.lean` owns shifted-dimension convergence and the
  termwise-zero-locus quasi-isomorphic replacement theorem.  Its categorical input is the
  chapter-neutral `CategoryTheory.IsCohomologicalDimensionFunction`; its conclusion uses the
  generic `CochainComplex.termsIn` object property.
- `DifferentialGradedModule/DifferentialGraded.lean` owns the explicit graded-Hom submodule,
  Hom differential, homogeneous composition, DG enrichment, and the closed-Hom/shift-morphism
  equivalence for right modules over a cochain DGA.
- `DifferentialGradedModule/PropertyI.lean` owns the model-independent formulation of property
  `(I)`, as a specialization of a generic sequential inverse filtration to admissible epimorphisms
  and products of chosen dual shifts. `DifferentialGradedModule/PropertyI/Milnor.lean` adds its
  quotient-product comparison and Milnor short-exact sequence.
- `CochainDGAlgebra/Hom/Restriction.lean` owns restriction of scalars along a cochain-DGA
  homomorphism, including ordinary, DG, closed-category, homotopy-category, and explicit
  localization-lift APIs together with identity/composition naturality.
- `CochainComplex/DifferentialGraded.lean` owns the explicit `R`-linear differential graded
  category on cochain complexes in an `R`-linear preadditive category, and its canonical
  automatically inferred `ℤ`-linear specialization.  It provides the Hom-complex, differential,
  identity, and homogeneous-composition computation surface.
  `CochainComplex/Functor/DifferentialGraded.lean` adds the DG functor induced by an additive
  functor, including its concrete object/cochain action and the induced `Comp`/`K` computations.
- `CochainComplex/HomComplex/Precomposition.lean` owns the contravariant source action on a
  Hom complex, including degreewise computation and the identity/composition laws.
  `CochainComplex/HomComplex/Precomposition/Injective.lean` adds the fixed-degree
  injectivity, surjectivity, exactness, and short-exact-row API against a termwise injective
  target.
- `CochainComplex/BoundedBelowReplacement` and `BoundedAboveReplacement` are symmetric small
  API families.  `Predicate` retains the literal source-facing bounded replacement conditions;
  `Resolution/Variable` owns Mathlib resolutions by `Plus.TermsIn P` and `Minus.TermsIn P`
  without recording a cutoff, including model morphisms, functors, and natural comparisons;
  `Resolution` and `Resolution/{Mono,Epi}` own the fixed-bound variants;
  `Resolution/Comparison` provides source-facing conversions in both directions; and `Existence`
  separates source-shaped existential theorems from canonical `Nonempty` entry points.
  `InjectiveResolution/FixedBound` and `ProjectiveResolution/FixedBound` are the thin
  injective/projective specializations.
- `CochainComplex/KInjective/Resolution.lean` and
  `CochainComplex/KProjective/Resolution.lean` specialize the same neutral right/left
  resolution owners to the `IsKInjective` and `IsKProjective` object properties.  They expose
  the traditional `complex`, `ι`/`π`, and quasi-isomorphism surface together with resolution
  morphisms, model functors, and natural comparison transformations; existence and functorial
  construction stay in separate leaves.
- `CochainComplex/FunctorialApproximation.lean` owns functorial cochain-complex
  approximations with a monomorphic, objectwise quasi-isomorphic comparison from the identity;
  injective and acyclic-killing constructions are clients of this neutral datum.
- `CochainComplex/Filtration/StrictReplacement.lean` adds the relative strict filtered
  replacement predicate `CochainComplex.FilteredReplacement.IsStrict`, parameterized by
  explicit filtered and graded comparison functors.
- `CochainComplex/Filtration/Truncation.lean` owns the canonical upper-truncation filtration,
  its finite-filtration witness, and its stage factorization through `truncLE`.
  `CochainComplex/Filtration/Truncation/Step.lean` owns the consecutive upper-truncation map,
  compatible adjacent-stage comparisons, and the graded-piece/cokernel interface.
- `CochainComplex/Truncation/Transition.lean` owns arbitrary-cutoff maps between canonical
  upper and lower truncations, so adjacent filtrations and sequential lower-truncation towers
  use one transition API. `CochainComplex/Truncation/LowerResolution.lean` owns the ordinary
  under-category resolution tower, its typeclass-visible stage/comparison/step properties, its
  canonical cone with projection computation, and its inverse-limit uniqueness API.  Its
  `Functoriality` leaf packages the canonical inverse system as a functor, supplies arbitrary-
  transition formulas, and identifies the resolution cone as the canonical source cone
  postcomposed with the resolution comparison.
  Its `Derived`, `Injective`, and `Injective/Derived` leaves respectively add derived-category
  images, countable K-injective limit closure, and the derived-limit comparison.  The generic
  K-injective limit criteria live separately in
  `CochainComplex/KInjective/{Limit,SequentialLimit,Replacement}`, while
  `CochainComplex/KInjective/DerivedProduct.lean` owns the K-injective specialization of
  derived-product preservation.
- `CochainComplex/Truncation/UpperResolution.lean` is the direct-system dual at the algebraic
  owner level: it packages bounded-above termwise-`P` resolutions of canonical upper
  truncations, their target cocone, and the map from the sequential colimit.  Its
  `Functoriality` leaf packages canonical truncation diagrams as a functor of the input complex,
  exposes the canonical target cocone, and supplies arbitrary-transition computation and
  naturality formulas.  Its `Colimit` leaf owns eventual homology stabilization and both the
  explicit comparison-iso and
  `PreservesColimit` criteria for that map to be a quasi-isomorphism.  Exact sequential colimits
  provide the canonical automatic `QuasiIso` instance; model-specific module or sheaf arguments
  only establish the corresponding exactness assumptions.  The combined
  `Resolution.exists_with_quasiIso_fromColimit` theorem is the short downstream entry point.
- `CochainComplex/Filtration/FilteredInjective.lean` specializes bounded-below termwise
  replacement complexes to finite filtered objects with filtered-injective terms.
  Its `Resolution` leaf separates strict replacement certificates from the source-facing
  quasi-isomorphism and comparison-map API; `Horseshoe` owns the structured split lower row and
  its middle quasi-isomorphism refinement; `Plus` owns the canonical repackaging from bounded-below
  complexes in the filtered-injective full subcategory.
- `CochainComplex/Filtration/Stupid.lean` owns the brutal-truncation filtration, its stage
  inclusion, finite-filtration witness, and comparison with `stupidTrunc`.
- `CochainComplex/InjectiveResolution.lean` specializes
  `Plus.TermsIn.QuasiIsoTo (isInjective A)` with the traditional `InjectivePlus`, `complex`, and
  `ι` surface.  It inherits resolution morphisms, model functors, and the comparison natural
  transformation from the property-neutral variable-bound owner, and adds the K-injective API,
  eventual negative-degree homology vanishing, and the bounded-below existence bridge.
  `CochainComplex/InjectiveResolution/Horseshoe.lean` packages a prescribed left resolution,
  a short exact resolving row, and its comparison with the source row; its middle-resolution
  projection is the short downstream entry point.
- `CochainComplex/CartanEilenberg/{Basic,Existence,Functoriality,Rows,Augmentation,Computations,
  Properties,ColumnFunctoriality,RowFunctoriality,DerivedPages,DerivedPageNaturality,Total,
  TotalFunctoriality,DerivedTotal,FilteredDerivedTotal,SpectralSequence,AssociatedDerivedPages,
  AlternativeFiltrations}.lean`
  owns Cartan--Eilenberg resolution infrastructure independently of a particular derived-functor
  construction.  `Basic` contains the resolution data, bottom-row augmentation, underlying
  bicomplex, column and row views, the four resolution-to-column isomorphisms, and their
  owner-scoped `*.resolutionAugmentation_spec` compatibility laws; `Existence`
  owns the bounded-below existence entry point.  `Functoriality` owns the neutral mapped
  bicomplex and transports the column comparisons through additive functors and homology;
  `Rows` evaluates them and compares column terms with the actual cycles, differential images,
  and homology objects of a row.  `Augmentation` exposes the four parallel column augmentations
  and identifies their degree-zero components with the maps induced by the global augmentation.
  `Computations` is the small convenience reexport of those three API leaves, while `Properties`
  owns boundedness, exactness, injectivity, K-injectivity, and support results.
  `HomologicalComplex/DoubleComplex/ColumnTransport.lean` owns transport of an arbitrary double
  complex across a family of column isomorphisms.  `ColumnFunctoriality` specializes that neutral
  construction to chosen column resolutions through
  `Column.{resolutionMap,resolutionBicomplex,resolutionBicomplexIso,resolutionHom}`, while
  `RowFunctoriality` exposes the complementary directional mapped-homology comparisons.
  `DerivedPages` and `DerivedPageNaturality` identify the nonnegative initial pages with right
  derived functors and record their differential compatibility.  `Total` and
  `TotalFunctoriality` construct the injective total and its mapped comparison; `DerivedTotal`
  exposes `MappedTotal.homologyIso` for an arbitrary localization, while
  `FilteredDerivedTotal` supplies `First.filteredTotalHomologyIso` and
  `Second.filteredTotalHomologyIso` as the two direct filtered abutment comparisons.
  `SpectralSequence`
  removes CE support bookkeeping from existence, boundedness, finiteness, and convergence calls;
  `AssociatedDerivedPages` composes association data with the derived-page identifications;
  `AlternativeFiltrations` owns the stupid/truncation constructions and their comparisons with
  the two standard Cartan--Eilenberg spectral sequences.
  `CartanEilenberg.lean` is the thin convenience import.
- `SpectralSequence/Grothendieck/{Basic,Map,Map/Category,Existence}.lean` owns the neutral
  Grothendieck spectral-sequence realization: page-two and abutment target objects, explicit
  filtered/spectral association data, independent boundedness/finite-filtration/convergence
  fields, componentwise naturality, identity/composition of realization maps, and the canonical
  bounded-below right-derived existence theorem.  It depends on the generic filtered-complex
  and right-derived owners, not on any chapter facade.
- `CochainComplex/InjectiveResolution/Comparison.lean` owns the unique homotopy-category
  comparison of two injective resolutions of one cochain complex; it does not choose a derived
  category.
- `CochainComplex/BoundedAboveReplacement.lean` owns `Minus.TermsIn`, its variable-bound
  `QuasiIsoFrom` localizer-resolution facade, the generic bounded-above termwise-epimorphic
  replacement predicates, and the property-neutral existence API under `ContainsZero` and
  `HasEpiCover`. Its
  `Minus.TermsIn.Bounded.QuasiIso.toProjectiveResolution` and
  `Minus.TermsIn.Bounded.QuasiIso.Epi.toProjectiveResolution` bridges package a concrete
  replacement directly as a cochain-complex projective resolution.
  `CochainComplex/BoundedAboveReplacement/Serre.lean` adds the seeded
  termwise-Serre subcomplex replacement under `ObjectProperty.HasEpiLift`.
- `CochainComplex/Bounded/Exact.lean` owns the finite-limit and finite-colimit preservation
  instances for the canonical inclusions of bounded-below, bounded-above, and bounded cochain
  complexes, independently of abelian or derived-category structure.
- `CochainComplex/Bounded/Abelian.lean` exposes the kernel, cokernel, and finite-product closure
  bridges that let Mathlib assemble canonical abelian structures on all three bounded complex
  categories without source-local instances.
- `CochainComplex/Bounded/Functor.lean` extends Mathlib's bounded-below termwise functor through
  `Functor.Cochain.Minus` and `Functor.Cochain.Bounded`.  These namespaces own the map,
  object/morphism computation, inclusion and composition comparisons, additive instances, and
  canonical shift-commuting structures.
- `CochainComplex/ProjectiveResolution/Basic.lean` specializes
  `Minus.TermsIn.QuasiIsoFrom (isProjective A)` with the traditional `ProjectiveMinus`,
  `complex`, and `π` surface. It inherits resolution morphisms, model functors, and the comparison
  natural transformation, and adds eventual positive-degree homology vanishing and the
  bounded-above existence/termwise-epimorphic bridge;
  `CochainComplex/ProjectiveResolution.lean` adds their K-projective instances.
- `HomologicalComplex/MonoEpi.lean` owns degreewise monomorphism and epimorphism detection for
  arbitrary complex shapes; chain and cochain complexes use it only as specializations. It also
  owns `Functor.{mono_of_mono_map_f,epi_of_epi_map_f,isIso_of_isIso_map_f}`, the generic
  reflection bridges for complex-valued functors.
- `HomologicalComplex/Image.lean` owns the map induced on the image of a selected differential,
  its factorization and inclusion computations, identity and composition laws, and the resulting
  fixed-degree image functor for an arbitrary complex shape.  It also exposes the standard
  successor-degree specialization for cochain complexes.
- `HomologicalComplex/DoubleComplex/Row.lean` owns the canonical comparisons between cycles,
  differential images, and homology in a row and the corresponding evaluated column objects.
  It packages the maps induced by a morphism into a row together with their computations,
  uniqueness principles, precomposition naturality, and the resulting whole homology-complex
  isomorphism, independently of Cartan--Eilenberg data.
- `HomologicalComplex/DoubleComplex/ColumnTransport.lean` owns the shape-independent operation
  of transporting horizontal differentials through column isomorphisms, its replacement double
  complex, and the comparison back to the original double complex.  Resolution-specific clients
  should import this leaf directly when their construction is not Cartan--Eilenberg-specific.
- `HomologicalComplex/DoubleComplex/Functor.lean` names termwise application of a functor to both
  directions of an arbitrary-shaped double complex. `DoubleComplex/PreservesHomology.lean`
  assembles local homology-preservation comparisons into an isomorphism of row-homology
  complexes, with an evaluated component API.
- `HomologicalComplex/CanonicalRows.lean` owns the shape-independent map from the image of an
  incoming differential to cycles and both canonical short exact rows
  cycles--term--image and image--cycles--homology; a `CochainComplex C ℤ` namespace exposes the
  usual successor-degree specialization.
- `HomologicalComplex/PreservesHomology.lean` turns splittings of those rows, or injectivity of
  cycles and the incoming differential image, into local preservation of homology. It also owns
  the canonical complex-level `mapHomologyIso` and its naturality theorem.
- `HomologicalComplex/DifferentialRescale.lean` is the shape-generic owner for source-degree
  rescaling by central units: `Rescale.Units` exposes the unit-family scalar, map, componentwise
  functor formulas, inverse equivalences, and compatibility laws. `DifferentialRescale/Linear.lean`
  supplies the linear scalar bridge and `IsPotential` gauge API; the cochain leaves do not duplicate
  this root construction.
- `CochainComplex/DifferentialRescale/{Functor,Homology}.lean` is a thin integer/cochain
  specialization: it names the constant-unit and potential formulas, exposes the all-pairs
  differential and componentwise map formulas, retains source-facing map/iso bridges, and derives
  the homology comparison from the generic gauge API.
- `HomologicalComplex/ShortExact/QuasiIso.lean` supplies the shape-independent middle
  quasi-isomorphism criterion for a morphism of short exact rows, symmetric to Mathlib's
  outer-component criterion.
- `Homotopy/Triple.lean` owns endpoint-map triples with a connecting homotopy for arbitrary
  homological complexes, together with symmetric precomposition/postcomposition maps,
  `HomotopyTriple.functor`, and the source-precomposition natural transformation.
- `Homotopy/Equiv.lean` equips the shape-independent homotopy-equivalence morphism property with
  multiplicativity and isomorphism stability, so functor-specific preservation leaves can use
  canonical `MorphismProperty.inverseImage` statements.
- `Homotopy/Contractible.lean` owns the shape-independent contractibility proposition, the
  zero-complex contraction constructor from an `IsZero` complex (without an ambient zero-object
  assumption), and the homotopy-equivalence invariance/specification bridges; only the explicit
  equivalence with the canonical zero complex requires `HasZeroObject`.
- `Homotopy/Cylinder.lean` owns the shape-independent functorial cylinder, the endpoint and
  projection natural transformations `ι₀.natTrans`, `ι₁.natTrans`, and `π.natTrans` with named
  objectwise `.app` reductions, and its `HomotopyTriple` corepresenting equivalence; the totality
  hypothesis on the shape is imported from `ComplexShape.lean`.
- `Homotopy/CofiberShortComplex.lean` owns the generic chain-complex sequence
  `L ⟶ homotopyCofiber φ ⟶ K⟦-1⟧`, its explicit degreewise splitting, short exactness, and the
  identification of its boundary with `φ⟦-1⟧'`.
- `CategoryTheory/Homology/ChainShift.lean` owns the chain-complex shift degree identifications,
  including the canonical specialization `(K⟦-1⟧).X (n + 1) ≅ K.X n` for natural degrees.
- `Homotopy/CylinderShortComplex.lean` is the chain-cylinder specialization of that generic
  cofiber owner at `biprod.lift (𝟙 A) (-𝟙 A)`. It retains short cylinder-facing names while its
  data maps and splitting delegate to `Homotopy/CofiberShortComplex.lean`; the universal mapping
  property is supplied by the generic `ShortComplex.DegreewiseSplitting` API.
- `Homotopy/Whisker.lean` packages simultaneous source and target whiskering for homotopies of
  arbitrary homological complexes.
- `HomotopyCategory/` contains constructions that stop before localization.
  `HomotopyCategory/Bounded.lean` owns the bounded-above and bounded homotopy categories and their
  induced functors. `HomotopyCategory/Bounded/Functor.lean` adds pointwise computation and the
  three natural comparisons between termwise cochain mapping and passage to the homotopy category.
  `HomotopyCategory/QuasiIso.lean` owns the saturation and triangulated-localization structure
  of unbounded homotopy quasi-isomorphisms, while Mathlib remains the owner of their underlying
  property and shift compatibility. `HomotopyCategory/QuasiIso/Bounded/Refinement.lean` owns the
  directional truncation refinements for `K⁺(A) ⥤ K(A)` and `K⁻(A) ⥤ K(A)` and registers the
  resulting target/source refinement classes, so denominator and localization-comma finality is
  inferred without local instances. `HomotopyCategory/KInjective/Characterization.lean` and its
  `KProjective` dual expose the zero-Hom criteria for acyclic source and target complexes without
  local quotient-functor notation.
- `HomotopyCategory/Termwise/{BoundedBelow,BoundedAbove}.lean` own the property-neutral
  `HomotopyCategory.Plus.termsIn` / `HomotopyCategory.Minus.termsIn` full subcategories, the
  quotient bridges from `Plus.TermsIn` and `Minus.TermsIn`, and their forgetful-composite
  isomorphisms. `HomotopyCategory/Termwise.lean` is the symmetric convenience import.
  `HomotopyCategory/Injective.lean` specializes that layer to `K⁺ᵢ(𝒜)`,
  together with its cochain-to-homotopy bridge.
  `HomotopyCategory/Injective/Mathlib.lean` bridges `K⁺(InjectiveObject 𝒜)`
  and its Mathlib inclusion to that source-faithful full-subcategory model.
  `HomotopyCategory/Injective/Resolution.lean` owns objectwise resolution
  choices, the canonical existence of a quasi-isomorphism into the injective
  subcategory, and their functorial homotopy-category realizations.
  `HomotopyCategory/Injective/Functor.lean` owns the triangulated-functor
  assertion without a derived-category parameter; `Injective/Localization.lean`
  owns quasi-isomorphism inversion and the criterion for an arbitrary
  localization model.
- `ShortComplex/DiagramHomology.lean` owns the variance-neutral pointwise comparison between the
  diagram of homology objects and homology of the pointwise diagram. Both limit and colimit APIs
  reuse its `componentIso`, `diagramIso`, `comparisonIso`, and naturality law.
- `ShortComplex/Limits.lean` owns the canonical comparison between homology and an exact limit
  of short complexes, both projection formulas, diagram naturality, the general
  `lim.PreservesHomology` bridge, the exact-limit preservation instance, and the discrete product
  specialization.
  `ShortComplex/Colimits.lean` dually owns the explicit componentwise colimit cocone, its chosen
  colimit comparison, and both cocone-leg computations. `ShortComplex/Colimits/Homology.lean`
  owns the induced colimit--homology comparison, its naturality and leg formulas, the generic
  `PreservesHomology` bridge, and the exact-colimit preservation instance.
- `DerivedCategory/ModuleEmbedding.lean` owns the standard degree-zero bridge
  `ModuleCat.single0Functor` and `ModuleCat.single0`.
- `DerivedCategory/ModuleCat.lean` owns the standard derived-category model of modules, while
     `DerivedCategory/ModuleCat/Sequential.lean` owns its sequential-inverse-system specialization.
- `DerivedCategory/AddCommGrpCat.lean` owns the standard derived-category model of additive
  commutative groups, while `DerivedCategory/AddCommGrpCat/Sequential.lean` owns its sequential
  inverse-system specialization.
- `DerivedCategory/KInjective.lean` and `DerivedCategory/KProjective.lean` own the generic
  quasi-isomorphism transport and uniqueness-up-to-homotopy API for maps into K-injectives and
  out of K-projectives. Their `Bounded` leaves specialize this to `InjectivePlus` and
  `ProjectiveMinus`, while keeping a selected `HasDerivedCategory` parameter only on the
  actual homotopy-to-derived comparison maps. `KProjective/Vanishing.lean` records support-based
  Hom vanishing, and `KProjective/Lift.lean` uses it to expose generic and `ProjectiveMinus`
  homotopy lifts through maps which are cohomology isomorphisms above a bound and epimorphisms at
  the bound.
- `DerivedCategory/TruncationFiltration.lean` owns the canonical truncation filtration on a
  chosen derived-category representative, its finite-filtration witness, and Prop-valued
  stage-comparison existence APIs.
- `CategoryTheory/DerivedCategory/Monoidal/Tensor.lean` owns the generic fixed-factor derived
  tensor functors.  This is the narrow layer for one-variable shift and triangulated exactness;
  new consumers should use `DerivedTensor.Right.functor` and the scoped notation `⊗ᴸ`.
  `CategoryTheory/DerivedCategory/Monoidal/Tensor/Bifunctor.lean` instead owns the total
  two-variable left-derived tensor functor, its fixed-variable views, and its universal counit.
  `Tensor/Braiding.lean` derives the 0BYI symmetry as a natural isomorphism of those bifunctors,
  so functoriality in both variables is primitive API rather than an objectwise afterthought.
  `DerivedCategory/ModuleCat/Tensor.lean` supplies the canonical module-category derivability
  instances. `DerivedCategory/TensorProduct.lean` is only the historical explicit-base-ring
  compatibility surface; it must not be used as a second owner for bifunctoriality.
- `DerivedCategory/Monoidal/KFlat.lean` owns the genuinely monoidal model obtained by localizing
  K-flat homotopy objects.  Its denominator system is monoidal because both tensor factors are
  K-flat; no API may replace this with the false assertion that arbitrary quasi-isomorphisms in
  the whole homotopy category are stable under tensor.  The localization and tensor-descending
  hypotheses remain visible proof boundaries until their proofs no longer contain placeholders,
  because installing them globally would let proof debt choose concrete localized tensor data.
- `CochainComplex/KFlat/ModuleCat/Resolution.lean` owns unbounded K-flat, termwise-flat resolution
  existence for module complexes and the corresponding localization-cover propositions.
  `KFlat/QuasiIso.lean` owns the shape-general tensor invariance theorem, while
  `KFlat/ModuleCat/QuasiIso.lean` removes the resolution hypothesis for the module specialization.
- `DerivedCategory/ScalarExtension.lean` owns derived extension of scalars, and
  `DerivedCategory/ScalarExtension/Composition.lean` owns its iterated-to-direct comparison.
- `CategoryTheory/DerivedCategory/Monoidal/TorAmplitude.lean` owns Tor-amplitude and finite
  Tor-dimension for arbitrary monoidal abelian categories. `DerivedCategory/TorAmplitude.lean`
  contains only the explicit-base-ring `ModuleCat` specialization and source-facing bridges.
- `DerivedCategory/PseudoCoherent/Relative.lean` aggregates the presentationwise relative
  pseudo-coherence API for derived objects, complexes, and modules.  Its `ChangeOfBase` leaf
  stays separate because it additionally depends on pseudo-coherent ring maps.
- `DerivedCategory/Completeness.lean` owns derived completeness with respect to an ideal, through
  localization-away derived-Hom vanishing and its module-level degree-zero specialization.

The leaves in this subtree do not import Chapter 15.  Chapter files may provide model-specific
instances of the Prop derivability interfaces and retain historical names as compatibility
surfaces.
