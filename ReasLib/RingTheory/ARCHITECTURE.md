# RingTheory Shared Library Architecture

## Purpose

Reusable commutative algebra abstractions promoted from the Stacks Project formalization.
Designed as a natural extension of `Mathlib.RingTheory.*`.

## Module Map

```
RingTheory/
├── Algebra/
│   ├── IsEpi.lean                    — universal mapping and tensor base-change consequences of algebra epimorphisms
│   ├── IsEpi/
│   │   └── ResidueField.lean          — prime-spectrum and residue-field consequences of algebra epimorphisms
│   ├── Tower.lean                     — elementary algebra-tower consequences
│   ├── TensorProduct.lean             — aggregate tensor-product algebra-map API
│   └── TensorProduct/
│       ├── RightMap.lean              — right-oriented tensor-product algebra map
│       ├── BaseChange.lean            — right-oriented tensor base-change coherence
│       ├── FinitePresentation.lean    — finite presentation under right tensoring
│       ├── Flat.lean                  — flatness of right-oriented tensor products
│       ├── Noetherian.lean            — Noetherianity from essentially finite type left factors
│       ├── Reduced.lean               — generic tensor injectivity and reducedness transports
│       ├── PerfectField.lean           — reduced tensor products over perfect fields
│       ├── Localization.lean          — localization transport for tensor-product reducedness
│       ├── PurelyInseparable.lean     — reducedness transport along purely inseparable lifts
│       └── Surjective.lean            — comap-oriented raw fiber and prime-height-defect support under surjective left base change
├── AlgHom/
│   └── Lifting.lean                    — explicit algebra-map lifting and its underlying ring square
├── AdicCompletion/
│   ├── AlgebraMap.lean                — extension ideals, completion maps along arbitrary algebra maps, and finite-stage/source-map computations
│   ├── Congruence.lean                — extended ideal powers and finite-stage evaluation kernels
│   └── Evaluation.lean                — compatibility of completion evaluation with quotient-stage transitions
├── Catenary.lean                      — aggregate catenary-ring API
├── Catenary/
│   ├── Basic.lean                     — IsCatenaryRing and ring-equivalence transport
│   ├── Universally.lean               — UniversallyCatenaryRing
│   ├── Localization.lean              — localization closure instances
│   ├── FiniteType.lean                — finite-type and essentially-finite-type closure
│   ├── Quotient.lean                  — quotient closure instances
│   ├── Local.lean                     — prime- and maximal-local TFAE criteria
│   ├── MinimalPrime.lean              — reduction to minimal-prime quotients
│   └── DimensionFunction.lean         — local dimension-function criterion
├── Coherent.lean                      — aggregate coherent-ring API
├── Coherent/
│   ├── Basic.lean                     — IsCoherentRing and Module.Coherent
│   ├── Operations.lean                — kernels, ranges, and cokernels of coherent modules
│   ├── ShortExact.lean                — coherent short-exact-sequence API
│   ├── FinitePresentation.lean        — coherence versus finite presentation
│   └── Noetherian.lean                — Noetherian rings are coherent
├── CompleteIntersection.lean          — aggregate complete-intersection API
├── CompleteIntersection/
│   ├── ARCHITECTURE.md                — predicate layers, data ownership, and instance policy
│   ├── Basic.lean                     — regular-sequence kernels, IsCompleteIntersectionOver
│   ├── CompleteLocal.lean             — RegularLocalPresentation, complete local intersections
│   ├── Local.lean                     — complete-intersection local and local CI rings
│   ├── Local/
│   │   └── RingHom.lean                — RingHom.IsLocalCompleteIntersection
│   ├── OverField.lean                 — global and local complete intersections over a field
│   ├── OverField/
│       └── Locality.lean              — equivalence transport and principal-open gluing
│   └── RelativeGlobal/
│       ├── Basic.lean                 — intrinsic relative global CI predicate
│       ├── Composition.lean           — composition stability
│       ├── Local.lean                 — prime-local regularity, flatness, and cotangent consequences
│       ├── QuotientLift.lean          — quotient lifts and syntomic lift covers
│       ├── RingHom.lean               — intrinsic and prime-local ring-hom formulations
│       ├── Stability.lean             — base change and localization stability
│       └── Syntomic.lean              — bridge to syntomic ring maps
├── Depth.lean                         — Ideal.depth, Ideal.regularSequenceLengths, moduleDepth
├── CohenMacaulay/
│   ├── Module.lean                    — Module.CohenMacaulay, Module.LocallyCohenMacaulay
│   ├── Module/
│   │   ├── Dimension.lean             — full-support local/quotient dimension formula
│   │   ├── Local.lean                 — linear-equivalence, local, and prime-localization bridges
│   │   ├── Polynomial.lean             — finite-variable polynomial base change
│   │   ├── PrimeChain.lean            — maximal-prime-chain dimension formula
│   │   ├── Quotient.lean              — principal quotient Cohen--Macaulay API
│   │   └── RegularSequence.lean       — support-dimension regular-sequence extensions
│   ├── Locus.lean                     — PrimeSpectrum.cohenMacaulayLocus and finite-type openness
│   ├── Fiber.lean                     — aggregate Cohen--Macaulay residue-field fiber API
│   ├── Fiber/
│   │   ├── Locus.lean                 — fiber loci, dimension strata, openness, and fiberwise density
│   │   ├── FieldExtension.lean        — local Cohen--Macaulayness under field extension
│   │   └── BaseChange.lean            — fiber-locus invariance under tensor base change
│   ├── Maximal.lean                   — Module.MaximalCohenMacaulay
│   ├── Ring.lean                      — CohenMacaulayRing
│   ├── Polynomial.lean                — finite-variable polynomial closure of CM rings
│   ├── TensorProduct/
│   │   └── FieldExtension.lean        — CM tensor products with an essentially finite type field side
│   ├── FlatLocal.lean                 — CM ascent and dimension equality for flat local maps
│   ├── Local.lean                     — principal-open locality of CohenMacaulayRing
│   ├── Catenary.lean                  — bridges from Cohen-Macaulayness to universal catenarity
│   └── SerreCondition.lean            — SerreConditionR, SerreConditionS, Module.SerreConditionS
├── Module/
│   ├── Support.lean                   — aggregate module-support API
│   ├── SupportDim.lean                — support dimension and full-support dimension
│   └── Support/
│       ├── BaseChange.lean             — tensor-product support under scalar extension
│       ├── Localization.lean           — support after localization at a prime
│       ├── RestrictScalars.lean        — support along surjective scalar maps
│       └── Annihilator.lean            — full support over the annihilator quotient
├── Completion.lean                    — aggregate adic-completion API
├── Completion/
│   ├── LocalRing.lean                 — IsCompleteLocalRing
│   ├── CohenRing.lean                 — IsCohenRing
│   ├── Flat.lean                      — flatness of Noetherian adic completion
│   └── FaithfullyFlat.lean            — Jacobson-radical and local faithful-flatness criteria
├── DirectLimit.lean                    — aggregate ring direct-limit API
├── DirectLimit/
│   ├── Core.lean                       — neutral system, comparison, local, and module API
│   ├── FlatModel.lean                   — flat finite-presentation model descent at a chosen stage
│   ├── Reindex.lean                    — aggregate order-isomorphism reindexing API
│   ├── Reindex/
│   │   ├── Core.lean                    — reindexed direct-limit maps and equivalence owner
│   │   └── Equiv.lean                   — generator and underlying-hom computation laws
│   ├── Algebra.lean                    — compatible systems and stage algebra structures
│   ├── Comparison.lean                 — chosen target equivalences and stage-map computations
│   ├── Constant.lean                   — constant-system equivalence and computations
│   ├── Domain.lean                     — domain closure for directed ring colimits
│   ├── Lift.lean                       — injectivity, surjectivity, and bijectivity criteria for lifts
│   ├── Local.lean                      — local-ring and local-hom closure for stages and lifts
│   ├── Tail.lean                       — aggregate cofinal-tail comparison API
│   ├── Tail/
│   │   ├── Core.lean                   — canonical full/tail maps and equivalence
│   │   ├── Properties.lean             — stage and finite-family representation results
│   │   └── Colimit.lean                — transport to a chosen full-colimit equivalence
│   ├── AtTargetMaximal.lean             — aggregate fixed-local-target localization API
│   ├── AtTargetMaximal/
│   │   ├── System.lean                 — compatible raw systems and contracted points
│   │   ├── Stage.lean                  — localized stages, transitions, and locality
│   │   ├── Colimit.lean                — localized direct limit and target comparison
│   │   ├── Equiv.lean                  — equivalence from an explicit inverse
│   │   └── LocalizationEquiv.lean      — presentation-localization equivalence
│   ├── Module/
│   │   ├── FinitePresentation.lean     — finite-presentation descent to a stage
│   │   └── Transport.lean              — module transport across a chosen target equivalence
│   └── Algebra/
│       ├── Base.lean                   — fixed-base algebra structures on ring direct limits
│       ├── BaseChange.lean             — tensor base-change comparisons
│       ├── CommAlg.lean                — bundled commutative-algebra diagrams
│       ├── Tensor.lean                 — tensor products and direct limits
│       ├── Tail.lean                   — aggregate cofinal-tail algebra API
│       ├── Tail/
│       │   ├── Core.lean               — stage algebra structures and tail transitions
│       │   ├── Colimit.lean            — tail direct-limit algebra maps and equivalences
│       │   ├── CommAlg.lean            — bundled commutative-algebra tail diagrams
│       │   └── Tensor.lean             — tensor transport and finite-stage representatives
│       ├── Approximation.lean           — finite-stage algebra approximation data
│       └── Approximation/
│           ├── Colimit.lean             — induced maps of source and target direct limits
│           ├── BaseChange.lean          — aggregate stage base-change API
│           ├── BaseChange/
│           │   ├── Core.lean            — stage tensor maps and computation laws
│           │   ├── Bijective.lean       — lightweight surjective/injective/bijective API
│           │   ├── Limit.lean            — base-change/limit pointwise naturality
│           │   └── Properties.lean      — localization properties
│           ├── Essential.lean          — essential-finite-type property layer
│           ├── Limit.lean              — stage-to-limit computation and scalar-tower API
│           ├── Local.lean               — local-ring and local-hom property layer
│           ├── Finiteness.lean          — Noetherian and finite-presentation consequences
│           ├── FiniteType/
│           │   └── Finiteness.lean      — ring-level finiteness consequences
│           ├── Flat.lean                — flatness consequences for approximations
│           ├── Module.lean              — aggregate finite-module approximation API
│           ├── Module/
│           │   ├── Core.lean             — concrete module-system owner and canonical instances
│           │   ├── BaseChange.lean       — finite-module compatibility names for generic base change
│           │   ├── Tail.lean             — cofinal-tail restriction of module systems
│           │   ├── Tail/
│           │   │   └── BaseChange.lean   — base-change map computations on module tails
│           │   ├── Reindex.lean          — order-isomorphic reindexing of module systems
│           │   ├── Reindex/
│           │   │   └── BaseChange.lean   — base-change map computations under module reindexing
│           │   └── Finiteness.lean       — Noetherian-stage finiteness consequences
│           ├── ModuleSystem/
│           │   ├── Core.lean             — general directed module-system owner, actions, and predicates
│           │   ├── BaseChange.lean       — generic transition/final tensor maps and equivalences
│           │   ├── Finiteness.lean       — generic final finite-presentation consequences
│           │   ├── Pushout.lean           — generic source-oriented module base change
│           │   ├── Flat.lean             — eventual flatness for arbitrary systems
│           │   └── Specialization.lean   — finite-module compatibility adapter
│           ├── Existence.lean            — existence of finite module approximations
│           ├── Pushout.lean              — final stage pushout criterion
│           ├── Pushout/
│           │   ├── Core.lean              — ring-level pushout owner
│           │   └── FinitePresentation.lean — limiting finite-presentation consequence
│           ├── Reindex.lean              — aggregate order-isomorphic reindexing API
│           ├── Reindex/
│           │   ├── Core.lean            — reindexed Hom/FiniteType data and computations
│           │   ├── Colimit.lean         — colimit identifications and naturality under reindexing
│           │   ├── BaseChange.lean       — stage base-change formulas under reindexing
│           │   └── Properties.lean      — locality and essential-finiteness under reindexing
│           ├── Tail.lean                — aggregate cofinal-tail restriction API
│           └── Tail/
│               ├── Core.lean            — restricted Hom/FiniteType data and computations
│               ├── Colimit.lean         — naturality of induced colimit maps under tails
│               ├── BaseChange.lean      — base-change computations and property transport on tails
│               └── Properties.lean      — locality and finiteness properties on tails
├── DiscreteValuationRing/
│   └── Extension/
│       ├── Basic.lean                 — IsExtensionOfDiscreteValuationRings
│       ├── Ramification.lean          — ramificationIndex, WeaklyUnramified
│       ├── Residue.lean               — residueDegree
│       ├── IntegralClosure.lean       — normalization extension instance
│       └── Tower.lean                 — ramification/residue multiplicativity
├── DividedPowers.lean                 — aggregate divided-power API
├── DividedPowers/
│   ├── ARCHITECTURE.md                — reusable layers, data ownership, and proof-debt boundary
│   ├── Category.lean                  — DividedPowerRing category
│   ├── Category/
│   │   ├── Extension.lean             — DividedPowerRing.extendsTo bridge
│   │   └── Extension/
│   │       └── Criteria.lean          — bundled extension criterion
│   ├── DifferentialGraded.lean        — aggregate compatible differential DP API
│   ├── DifferentialGraded/
│   │   ├── Compatibility.lean          — positive-even part and CompatibleDividedPowers
│   │   ├── BaseChange.lean             — scalar extension of grading, derivation, and DP data
│   │   └── AdjoinVariable.lean         — one-variable differential interface
│   ├── Extension.lean                 — DividedPowers.Extension and extendsAlong
│   ├── Extension/
│   │   └── Criteria.lean              — uniqueness and standard existence criterion
│   ├── Generators.lean                — generator-level divided-power axioms and realization
│   ├── Glue.lean                      — compatibility and gluing on infimum/supremum ideals
│   ├── LocallyNilpotent.lean          — local-nilpotence bridge for divided-power ideals
│   ├── Prime.lean                     — aggregate prime divided-power API
│   ├── Prime/
│   │   ├── Basic.lean                 — dpowPrime, correction term, IsDpowPrime
│   │   └── Characterization.lean      — prime-to-p uniqueness and existence
│   └── Quotient.lean                  — sub-DP ideals and quotient extension API
├── EssentialFiniteness.lean            — aggregate essential finite-presentation API
├── EssentialFiniteness/
│   ├── Basic.lean                      — Algebra/RingHom essential finite presentation owners
│   ├── AtPrime.lean                    — algebra-side finite presentation near a target prime
│   ├── Presentation.lean               — coefficient descent and composition presentation API
│   ├── BaseChange.lean                 — tensor-right computations and algebra base change
│   └── RingHom.lean                    — ring-hom composition and base-change stability
├── Etale/
│   └── Neighborhood/
│       ├── Pointed.lean                — canonical projection to the base residue field
│       └── Localization.lean           — named prime-localization map, algebra, and residue-field equivalence
├── Extension/
│   └── Presentation/
│       └── Localization.lean           — contraction, local ring, and localized-relation data of a presentation
├── Flatness/
│   ├── LocallyFree.lean              — Module.LocallyFree, FiniteLocallyFree, FiniteLocallyFreeOfRank
│   ├── MittagLeffler.lean            — directed-system and module Mittag-Leffler core
│   └── MittagLeffler/
│       └── Properties.lean            — constant presentations and finite-presentation instance
├── FiniteFree.lean                    — RingHom.FiniteFree and algebra-map bridge
├── Finiteness/
│   └── Projective.lean                — Module.FiniteProjective, ring-general retract closure, and scalar-extension/descent API
├── Henselian/
│   ├── DirectLimit.lean               — henselian and strict-henselian directed-colimit instances
│   ├── Equiv.lean                    — ring-equivalence transport for henselian and strict henselian local rings
│   ├── FiniteEtale.lean               — finite-etale reduction equivalence over a henselian pair
│   ├── Flat.lean                     — flatness of henselizations and ind-etale local algebras
│   ├── Henselization.lean            — IsHenselizationOf and residue-field equivalence
│   ├── Henselization/
│   │   ├── Comparison.lean            — explicit local comparison maps of henselizations
│   │   └── BaseChange/
│   │       └── AtPrime.lean           — localized-tensor henselization base change at lying-over primes
│   ├── StrictHenselian.lean          — StrictHenselianLocalRing
│   ├── StrictHenselization.lean      — IsStrictHenselizationOf
│   └── StrictHenselization/
│       ├── Comparison.lean            — residue-compatible local comparisons
│       ├── Composition.lean           — composition with a henselization
│       └── BaseChange/
│           ├── AtPrime.lean           — localized-tensor strict henselization and uniqueness
│           ├── AtPrime/
│           │   └── Tensor.lean        — prime-residue-field tensor specialization
│           └── Tensor.lean            — tensor base change with an explicit comparison
├── Ideal/
│   ├── Adic/
│   │   └── SeparatedQuotient.lean     — I-adic separated quotient ring/module and canonical actions
│   ├── AssociatedGraded/
│   │   ├── Basic.lean               — quotient-Rees associated graded rings and I-adic module pieces
│   │   └── Functoriality.lean        — degreewise computations and composition of associated graded maps
│   ├── Cotangent/
│   │   ├── Equiv.lean                 — cotangent modules under algebra equivalences
│   │   └── Localization.lean           — cotangent modules at prime localizations
│   ├── IdempotentLifting.lean        — finite- and integral-algebra idempotent-lifting predicates
│   ├── KoszulRegular.lean             — Zariski-local Koszul-regular ideals
│   ├── KoszulRegular/
│   │   ├── Equiv.lean                 — transport of Koszul-regular ideals along ring equivalences
│   │   └── FaithfullyFlat.lean        — faithfully-flat descent of Koszul-regular ideals
│   ├── LocalGeneration.lean           — common principal-open finite-family generation predicate
│   ├── LocallyNilpotent.lean         — Ideal.IsLocallyNilpotent and nilradical/image API
│   ├── MinimalPrime.lean              — aggregate minimal-prime localization API
│   ├── MinimalPrime/
│   │   └── Localization.lean          — zero-dimensional, nilpotence, and field consequences at minimal primes
│   ├── OfDefinition.lean             — local-ring Ideal.IsIdealOfDefinition
│   ├── Principal.lean                — principal ideal API
│   ├── Quotient.lean                 — aggregate prime-quotient API
│   ├── Quotient/
│   │   ├── Prime.lean                 — quotient primes and contraction computations
│   │   └── PrimeSpectrum.lean         — quotient-spectrum homeomorphism and zero-locus dimension API
│   ├── QuasiRegular.lean             — Zariski-local quasi-regular ideals and hierarchy bridges
│   ├── QuasiRegular/
│   │   ├── Cotangent.lean             — finite-projective cotangent consequence
│   │   └── FaithfullyFlat.lean        — faithfully-flat descent of quasi-regular ideals
│   ├── Regularity.lean               — Zariski-local regular and H1-regular ideals
│   └── Regularity/
│       ├── FaithfullyFlat.lean        — faithfully-flat descent of H1-regular ideals
│       └── ProjectiveDimension.lean  — regularity from finite projective dimension and a finite-locally-free cotangent module
├── LocalProperty.lean                — RingPropertyIsLocal and mathlib locality bridges
├── LocalProperty/
│   └── FiniteType.lean               — locality of finite type over ℤ
├── LocalRing.lean                    — aggregate local-ring API
├── LocalRing/
│   ├── AdjoinRoot.lean                 — local `AdjoinRoot` quotients, locality, and residue-field equivalences
│   ├── Branches.lean                  — branch and geometric-branch counts from henselizations
│   ├── DimensionOne.lean              — minimal-prime API for one-dimensional local rings
│   ├── DimensionOne/
│   │   └── MinimalPrime.lean           — products of minimal-prime localizations and power/image criteria
│   ├── Finite.lean                    — closed-point fibers, residue fields, and locality for module-finite local algebras
│   ├── FiniteType.lean                — aggregate finite-type local-domain fiber API
│   ├── FiniteType/
│   │   ├── ClosedFiber.lean           — maximality, finiteness, and residue fields in finite fraction-field closed fibers
│   │   └── Semilocal.lean             — semilocality from a finite-type one-dimensional local domain map
│   ├── ResidueField/
│   │   ├── Generation.lean            — finite generation of residue-field extensions
│   │   ├── Map.lean                   — residue-field algebra and scalar-tower bridges along lying-over primes
│   │   ├── MaximalIdeal.lean          — maximal-ideal quotient and residue-field comparisons
│   │   ├── Quotient.lean              — prime-quotient residue-field comparisons
│   │   └── Transcendence.lean         — residue-field transcendence API
│   ├── Unibranch.lean                 — `Unibranch.reduction`, `Unibranch.normalization`, and geometric-unibranch conditions
│   └── Wedge/
│       ├── Compatibility.lean         — residue compatibility in finite local-ring families
│       ├── Basic.lean                 — compatible-residue subring, presentations, and IsWedgeOf
│       └── StrictHenselianDvr.lean     — finite strictly henselian DVR family package for wedge factors
├── Kaehler/
│   └── FormallyEtale.lean              — diagonal quotient-power maps for formally etale algebra maps
├── KrullDimension/
│   ├── Fiber.lean                     — local fiber rings, prime height defects, and raw-fiber/order-height bridges
│   ├── Fiber/
│   │   └── Valuation.lean             — valuation-ring special and generic fiber dimensions
│   ├── Relative.lean                  — relative dimension and its bounded locus on affine prime spectra
│   ├── Relative/
│   │   ├── Transport.lean             — raw-fiber, open-embedding, equivalence, localization transport, and chartwise fiber bounds
│   │   ├── BaseChange.lean            — tensor-product base change of bounded relative-dimension loci
│   │   ├── QuasiFinite.lean           — quasi-finite polynomial charts and their relative-dimension bounds
│   │   ├── FiniteType.lean            — finite-type relative-dimension neighborhoods and principal-open refinements
│   │   └── FinitePresentation.lean    — open and quasi-compact bounded loci for finitely presented algebras
│   ├── Maps.lean                      — Krull-dimension comparison under surjective spectral maps
│   ├── QuasiFinite.lean               — quasi-finite height, local-dimension, and local-fiber-dimension comparison
│   ├── Etale.lean                     — etale local Krull-dimension invariance
│   ├── GoingDown.lean                 — local dimension and prime-height formulas for going-down maps
│   ├── Integral.lean                  — Krull-dimension API for integral maps
│   ├── Prime.lean                     — quotient dimensions as prime-spectrum coheights
│   ├── RegularSequence.lean            — dimension drop for regular-sequence prefixes
│   ├── FiniteType.lean                — finite-type domains over a field and transcendence degree
│   └── FiniteType/
│       ├── DimensionFormula.lean      — canonical prime-spectrum and named-prime dimension formulas for finite-type domain maps
│       ├── Local.lean                 — pointwise, equidimensional, and closed-point dimensions of finite-type affine spectra
│       └── ResidueField.lean          — finite-type residue-field dimension API
├── Localization.lean                 — aggregate localization API
├── Localization/
│   ├── AtPrime/
│   │   ├── AlgEquiv.lean             — ring equivalences between prime localizations
│   │   └── Int.lean                  — canonical `p`-local integers and their prime-ideal instance
│   ├── BasicOpen.lean                — principal-open inclusions and localization comparisons
│   ├── FractionRing/
│   │   ├── IntegralClosure.lean       — semilocal one-dimensional integral closures in fraction fields
│   │   ├── Jacobson.lean              — simultaneous Jacobson-radical denominators in a finite common-fraction-field family
│   │   ├── SubringFamily.lean         — finite common-fraction-field subring families, intersections, and pairwise tensor maps
│   │   ├── SubringPair.lean           — common-fraction-field subring pairs, intersections, scalar towers, and tensor maps
│   │   └── SubringPair/
│   │       └── Valuation.lean         — valuation/DVR criteria for common-fraction-field subring pairs
│   ├── Ideal.lean                    — quotient-localization equivalence via ideal contraction
│   ├── PrimeAvoidance.lean           — finite-prime avoidance submonoids and semilocal localizations
│   ├── StandardOpenCover.lean        — finite principal-open covers and restrictions
│   ├── TensorProduct.lean             — right-oriented tensor-product localizations
│   ├── TotalQuotient.lean            — total quotient rings and induced maps
│   └── TotalQuotient/
│       └── Algebra.lean              — flat-algebra maps of total quotient rings
├── Nilpotent/
│   └── GeometricallyReduced.lean      — aggregate geometric-reducedness closure API
│       ├── GeometricallyReduced/CharZero.lean — characteristic-zero field-extension specialization
│       ├── GeometricallyReduced/FilteredColimits.lean — filtered-colimit closure over arbitrary indexing categories
│       ├── GeometricallyReduced/Localization.lean — arbitrary-localization closure and standard-localization instance
│       ├── GeometricallyReduced/MinimalPrime.lean — local-to-global criterion at minimal-prime localizations
│       ├── GeometricallyReduced/Perfect.lean — geometric reducedness over a perfect field
│       ├── GeometricallyReduced/Polynomial.lean — polynomial closure over arbitrary commutative bases
│       ├── GeometricallyReduced/PurelyInseparable.lean — finite purely inseparable, first-root, and perfect-closure criteria
│       ├── GeometricallyReduced/Separable.lean — invariance under separable algebraic base change
│       └── GeometricallyReduced/TensorProduct.lean — field-extension tensor criteria and base-change owner
├── Normal/
│   ├── Ring.lean                     — IsNormalRing and ring-equivalence transport
│   ├── FilteredColimit.lean          — normality of filtered colimit cocones and under-category cocones
│   ├── Localization.lean             — normality under arbitrary localizations
│   ├── GeometricallyNormal.lean      — IsGeometricallyNormal owner
│   ├── GeometricallyNormal/
│   │   ├── FieldTests.lean            — equivalent field-extension test families
│   │   ├── Localization.lean         — geometric normality under localization
│   │   └── TensorProduct.lean        — normal tensor products with a geometrically normal factor
│   └── Nagata.lean                   — IsN1Ring, IsN2Ring, NagataRing, UniversallyJapaneseRing
├── Normalization.lean                — aggregate normalization-quotient API
├── Normalization/
│   ├── Basic.lean                     — total quotient normalization, quotient, δ-invariant
│   ├── OneDimensional.lean            — finite one-dimensional local normalizations
│   ├── OneDimensional/
│   │   ├── Henselization.lean          — reducedness, Nagata, and dimension under henselization and strict henselization
│   │   ├── Completion.lean             — local, reduced, Nagata, and dimension properties of maximal-ideal completion
│   │   ├── BaseChange.lean             — integral-closure comparisons after henselization, strict henselization, or completion
│   │   ├── DeltaInvariant.lean         — δ-invariant equalities for the three local normalization operations
│   │   └── Branches.lean               — minimal-prime branch bounds and wedge rigidity from the δ-invariant
│   └── BaseChange/
│       ├── Flat.lean                 — flat normalization and tensor comparison maps
│       └── Henselian.lean            — henselization, strict-henselization, and completion specializations
├── Polynomial.lean                    — aggregate polynomial-ring API
├── Polynomial/
│   ├── Flat.lean                      — flat coefficient extension on multivariate polynomials
│   ├── Lifting.lean                    — monic polynomial lifts along surjective ring homomorphisms
│   ├── Local.lean                      — maximal-ideal polynomial localization, residue-field model, and denominator-cleared minimal-polynomial lifts
│   ├── Evaluation.lean                 — eventual natural-tail evaluation and canonical representatives
│   ├── Numerical.lean                  — integer-indexed binomial-basis numerical polynomials
│   └── Numerical/
│       ├── Degree.lean                 — reusable strict degree bounds for numerical polynomials
│       ├── Difference.lean              — forward-difference closure and antidifference bridges
│       ├── Periodic.lean                — periodic polynomial consequences
│       ├── Representative.lean          — characteristic-zero-field polynomial representative bridge
│       └── RatPolynomial.lean            — compatibility import for the former path
│   ├── Splitting.lean                 — syntomic faithfully-flat splitting extensions of monic polynomials
├── Regular/
│   ├── Local.lean                    — principal-open locality of IsRegularRing
│   └── RingMap.lean                  — RingHom.Regular and regular-fiber API
├── RingHom.lean                       — aggregate local, fiberwise, faithfully-flat, pseudo-coherent, perfect, small-extension, and syntomic ring-hom API
├── RingHom/
│   ├── BaseChange.lean                — canonical tensor-product base change of ring homomorphisms
│   ├── BaseChange/
│   │   └── Surjective.lean            — surjectivity, kernel extension, and local-nilpotence transport
│   ├── FlatModel.lean                  — reusable flat module models with pushout and base-change data
│   ├── FormallyEtale/
│   │   ├── QuotientPow.lean           — quotient maps on ideal powers under formally etale surjections
│   │   └── AssociatedGraded.lean      — associated-graded bijectivity under formally etale surjections
│   ├── IndEtale.lean                  — aggregate ind-etale ring-map API
│   ├── IndEtale/
│   │   ├── Basic.lean                 — Raw and presentation-level ind-etale predicates
│   │   ├── BaseChange.lean            — tensor base-change stability
│   │   ├── Colimit.lean               — filtered-colimit closure
│   │   ├── Composition.lean           — composition and common-base comparisons
│   │   ├── Henselian.lean             — canonical residue-point lifting
│   │   ├── Henselian/
│   │   │   └── ResiduePoint.lean      — ideal/residue-map presentation of henselian lifts
│   │   ├── Localization.lean          — localization closure
│   │   └── Quotient.lean              — quotient closure
│   ├── Fiber.lean                     — aggregate fiberwise API; HasReducedFibers, FibersKrullDimLE
│   ├── Flat/
│   │   └── FilteredColimit.lean       — fixed-base flat filtered-colimit bridge
│   ├── FaithfullyFlat.lean            — closed-point criterion for flat ring maps
│   ├── FaithfullyFlat/
│       └── FilteredColimit.lean       — fixed-base faithfully-flat filtered-colimit closure
│   ├── Fiber/
│   │   ├── Quotient.lean              — quotient presentations of residue-field fibers
│   │   ├── ResidueField.lean           — target-prime and explicitly named source-prime residue maps
│   │   ├── ResidueFieldAtPrime.lean    — canonical fiber-prime residue-field equivalence
│   │   ├── Local.lean                 — fiber primes, local fiber rings, and canonical maps
│   │   ├── Local/
│   │   │   └── CompleteIntersection.lean — complete-intersection local-fiber condition
│   │   ├── LocalQuotient.lean         — local quotient presentations of fibers
│   │   ├── BaseChange.lean            — algebra equivalence for a tensor-product base-changed residue-field fiber
│   │   ├── Localization.lean          — fibers commute with principal localizations
│   │   └── Localization/
│   │       └── CompleteIntersection.lean — local-CI transport across that equivalence
│   ├── Local.lean                     — IsIsoOnLocalRings, TargetIsNoetherian
│   ├── Local/
│   │   └── AtPrime.lean               — finite presentation and flatness at a target prime
│   ├── LiftingSquare.lean              — generic ring-hom lifting squares
│   ├── PseudoCoherent.lean            — aggregate intrinsic pseudo-coherent ring-map API
│   ├── PseudoCoherent/
│   │   ├── Basic.lean                 — IsPseudoCoherentRingMap and regular-module bridges
│   │   └── Noetherian.lean            — Noetherian finite-type criterion
│   ├── Perfect.lean                   — aggregate intrinsic perfect ring-map API
│   ├── Perfect/
│   │   ├── Basic.lean                 — IsPerfectRingMap and perfect polynomial presentations
│   │   ├── Presentation.lean          — presentation transport and construction API
│   │   ├── TorDimension.lean          — model-parametric finite-Tor bridges
│   │   ├── Flat.lean                  — flat finite-presentation sources of perfectness
│   │   └── Regular.lean               — regular-map sources of perfectness
│   ├── SmallExtension.lean            — IsSmallExtension, local-Artinian projections, and square-zero kernel API
│   ├── SquareZero/
│   │   └── Local.lean                  — canonical closed point of a square-zero extension
│   ├── Syntomic.lean                  — aggregate syntomic ring-hom API
│   └── Syntomic/
│       ├── AtPrime.lean               — pointwise neighbourhood predicates and local criterion
│       ├── Basic.lean                 — Syntomic and local-complete-intersection fiber predicates
│       ├── BaseChange.lean            — tensor-product base-change stability of syntomic maps
│       ├── Composition.lean           — composition stability
│       ├── Cover.lean                 — finite and unit-ideal relative-global-CI covers
│       ├── LocalCompleteIntersection.lean — syntomic iff flat local CI
│       ├── Localization.lean          — finite principal-open locality of syntomic maps
│       └── Smooth.lean                — smooth ring maps are syntomic
├── Sequence.lean                      — aggregate finite-sequence regularity API
├── Sequence/
│   ├── Koszul.lean                    — aggregate finite-family Koszul API
│   ├── Koszul/
│   │   ├── ARCHITECTURE.md            — linear core, powered systems, and Koszul--Tate layers
│   │   └── Regularity.lean            — Koszul- and H1-regular sequence predicates
│   ├── Regularity.lean                — ring-equivalence and scalar-transport regularity
│   ├── Regularity/
│   │   ├── Append.lean                — quotient-by-prefix decomposition of regular sequences
│   │   ├── BaseChange.lean            — regular sequences under faithfully flat/base change
│   │   └── Permutable.lean            — permutations, sublists, and polynomial coordinates
│   ├── QuasiRegular.lean              — quotient-Rees ring presentation of quasi-regularity
│   └── QuasiRegular/
│       ├── Basic.lean                 — module-valued associated-graded comparison map
│       ├── Comparison.lean            — quotient-Rees and module-valued presentation bridge
│       ├── Regularity.lean            — regular/Koszul/H1 implications to quasi-regularity
│       └── Adic.lean                  — invariance under adic separated quotients
├── Seminormal.lean                   — SeminormalRing and AbsolutelyWeaklyNormalRing
├── RegularLocalRing/
│   ├── Parameters.lean               — parameter ideals and regular-system extension core
│   └── Parameters/
│       └── Properties.lean           — regular-sequence and quotient-regularity consequences
├── Smooth/
│   ├── AtPrime.lean                   — Algebra.SmoothAtPrime
│   ├── AtPrime/
│   │   ├── Lifting.lean                — primewise infinitesimal lifting criteria
│   │   ├── Map.lean                   — AlgHom.SmoothAtPrime
│   │   ├── Fiber.lean                 — local finite-presentation/flat/smooth-fiber criterion
│   │   ├── FieldExtension.lean        — pointwise smoothness under field extension
│   │   ├── Jacobian.lean              — Jacobian ideal and relative-global-CI criteria
│   │   └── Locality.lean              — global/primewise smoothness criterion
│   ├── Localization.lean              — source and target localization of smooth maps
│   ├── Locus/
│   │   └── BaseChange.lean            — flat tensor-product base change of smooth loci
│   ├── Pi.lean                        — finite products of smooth algebras
│   ├── QuotientLift.lean              — standard-smooth chart and cover lifts from quotients
│   ├── Resolution.lean                 — finite-presentation resolution condition at a target prime
│   ├── EssFinitePresentation.lean     — legacy compatibility import
│   ├── Standard.lean                   — aggregate standard-presentation API
│   ├── Standard/
│   │   ├── Basic.lean                  — Jacobian data and elementary/strictly standard elements
│   │   ├── BaseChange.lean             — coefficient base change of standard-element witnesses
│   │   ├── Linear.lean                 — linear polynomial quotients and submersive presentations
│   │   └── Normalized.lean             — finite normal forms and prescribed-generator presentations
│   ├── SingularLocus.lean             — nonsmooth loci, singular ideals, and target-ideal transport
│   ├── Topological.lean               — RingHom.FormallySmoothTopologically
│   └── Adic/
│       ├── Basic.lean                 — formally_smooth_for_adic
│       ├── BaseChange.lean            — adic formal-smooth base change
│       ├── Lifting.lean               — continuous adic lifts
│       └── Completion.lean            — maps of adic completions
├── Spectrum/
│   └── Maximal/
│       └── Over.lean                  — maximal-spectrum fibers over an ideal and the finite-local closed fiber
├── TensorProduct.lean                  — aggregate polynomial-presentation tensor-base-change API
├── Valuation.lean                      — aggregate valuation-ring API
├── Valuation/
│   ├── Characterization.lean           — source-facing valuation-ring criteria
│   ├── Localization.lean               — localization and quotient transport
│   └── Noetherian.lean                 — Noetherian valuation-domain dichotomy
├── TensorProduct/
│   └── MvPolynomial.lean               — polynomial base change, fiber-height, and prime-height-defect adapters
└── Topology/
    └── Adic/
        ├── Basic.lean                 — ideals of definition, pre-adic rings
        ├── Continuity.lean            — adic continuity criterion
        └── Complete.lean              — admissible and adic rings

FieldTheory/Separable/
└── Generated.lean                    — Algebra.IsSeparablyGenerated, Algebra.IsSeparableOver
```

## Dependency DAG

```
Mathlib ─┬─ Depth.lean
         │      └── CohenMacaulay/Module.lean
         │              ├── CohenMacaulay/Locus.lean
         │              │       └── CohenMacaulay/Fiber/Locus.lean ─┐
         │              ├── CohenMacaulay/Module/Dimension.lean     │
         │              ├── CohenMacaulay/Module/Local.lean         │
         │              ├── CohenMacaulay/Module/Polynomial.lean     │
         │              ├── CohenMacaulay/Module/PrimeChain.lean    │
         │              ├── CohenMacaulay/Module/RegularSequence.lean│
         │              │       └── CohenMacaulay/Fiber/FieldExtension.lean ─┼─ CohenMacaulay/Fiber/BaseChange.lean
         │              ├── CohenMacaulay/Ring.lean
         │              │       ├── CohenMacaulay/Local.lean
         │              │       ├── CohenMacaulay/Catenary.lean
         │              │       └── CohenMacaulay/Polynomial.lean
         │              └── CohenMacaulay/FlatLocal.lean
         │      └── CohenMacaulay/SerreCondition.lean
         ├─ Completion/LocalRing.lean
         │      └── Completion/CohenRing.lean
         ├─ Normal/Ring.lean
         ├─ Normal/Nagata.lean
         ├─ FieldTheory/GeometricRegularity.lean
         │      └─ Regular/RingMap.lean
         ├─ LocalRing/ResidueField/Map.lean ─┬─ LocalRing/ResidueField/Transcendence.lean
         │                                    └─ RingHom/Fiber/BaseChange.lean
         ├─ RingHom/Fiber/Quotient.lean ─┐
         ├─ RingHom/Fiber/Local.lean ────┼─ RingHom/Fiber.lean
         │                                └─ RingHom/Fiber/Local/CompleteIntersection.lean
         ├─ RingHom/Fiber/LocalQuotient.lean ┤
         ├─ RingHom/Fiber/BaseChange.lean ┼───────────────────────────────────┘
         ├─ RingHom/Fiber/Localization.lean ─┬─ RingHom/Fiber.lean
         │                                    └─ RingHom/Fiber/Localization/CompleteIntersection.lean
         ├─ CompleteIntersection/OverField.lean
         │      └─ CompleteIntersection/OverField/Locality.lean
         ├─ CompleteIntersection/RelativeGlobal/Basic.lean
         │      ├─ CompleteIntersection/RelativeGlobal/Composition.lean
         │      ├─ CompleteIntersection/RelativeGlobal/RingHom.lean
         │      ├─ CompleteIntersection/RelativeGlobal/Stability.lean
         │      └─ CompleteIntersection/RelativeGlobal/Syntomic.lean
         ├─ RingHom/Syntomic/AtPrime.lean
         │      └─ RingHom/Syntomic/Cover.lean
         ├─ CompleteIntersection/RelativeGlobal/Basic.lean ─┐
         ├─ RingHom/Syntomic/Cover.lean ─────────────────────┴─ CompleteIntersection/RelativeGlobal/QuotientLift.lean
         ├─ Extension/Presentation/Localization.lean
         │      └─ CompleteIntersection/RelativeGlobal/Local.lean
         ├─ Ideal/KoszulRegular.lean ─┬─ Ideal/KoszulRegular/FaithfullyFlat.lean ── Ideal/KoszulRegular/Equiv.lean
         │                            └─ CompleteIntersection/Local/RingHom.lean
         ├─ Ideal/LocalGeneration.lean ─┬─ Ideal/KoszulRegular.lean
         │                              ├─ Ideal/Regularity.lean ─┬─ Ideal/Regularity/FaithfullyFlat.lean
         │                              │                         └─ Ideal/Regularity/ProjectiveDimension.lean
         │                              └─ Ideal/QuasiRegular.lean ─┬─ Ideal/QuasiRegular/Cotangent.lean
         │                                                          └─ Ideal/QuasiRegular/FaithfullyFlat.lean
         ├─ Ideal/AssociatedGraded/Basic.lean ── Ideal/AssociatedGraded/Functoriality.lean
         │                                  └─ Sequence/QuasiRegular/Basic.lean ─┬─ Sequence/QuasiRegular/Adic.lean
         │                                                                          ├─ Sequence/QuasiRegular/Comparison.lean
         │                                                                          └─ Ideal/QuasiRegular.lean
         ├─ Sequence/Regularity.lean ─┬─ Sequence/Regularity/Append.lean
         │                            └─ Sequence/Regularity/BaseChange.lean
         └─ Sequence/Regularity/Append.lean ── Sequence/Regularity/Permutable.lean
         ├─ Sequence/Koszul/Regularity.lean ──── Sequence/QuasiRegular/Regularity.lean
         └─ Ideal/Adic/SeparatedQuotient.lean ── Sequence/QuasiRegular/Adic.lean
         ├─ RingHom/Local.lean
         │      └─ RingHom/Local/AtPrime.lean
         ├─ RingHom/SmallExtension.lean
         ├─ RingHom/Syntomic/Basic.lean
         │      ├─ RingHom/Syntomic/BaseChange.lean
         │      ├─ RingHom/Syntomic/Composition.lean
         │      ├─ RingHom/Syntomic/LocalCompleteIntersection.lean
         │      ├─ RingHom/Syntomic/Localization.lean
         │      └─ RingHom/Syntomic/Properties.lean
         ├─ RingHom/Syntomic/AtPrime.lean
         │      ├─ RingHom/Local/AtPrime.lean
         │      ├─ RingHom/Fiber/Local/CompleteIntersection.lean
         │      └─ CompleteIntersection/RelativeGlobal/RingHom.lean
         ├─ Henselian/Henselization.lean
         ├─ Henselian/Equiv.lean
         ├─ Henselian/StrictHenselian.lean
         └─ Henselian/StrictHenselization.lean
         ├─ DividedPowers/Category.lean
         ├─ DividedPowers/DifferentialGraded/ChainAlgebra.lean
         │      ├─ DividedPowers/DifferentialGraded/BaseChange.lean
         │      └─ DividedPowers/DifferentialGraded/AdjoinVariable.lean
         ├─ DividedPowers/Extension.lean
         │      └─ DividedPowers/Extension/Criteria.lean
         ├─ DividedPowers/Generators.lean
         ├─ DividedPowers/Glue.lean
         ├─ DividedPowers/Prime/Basic.lean
         │      └─ DividedPowers/Prime/Characterization.lean
         ├─ DividedPowers/Quotient.lean
         ├─ Algebra/TensorProduct/RightMap.lean
         │      └─ Algebra/TensorProduct/FinitePresentation.lean
         ├─ Algebra/TensorProduct/Flat.lean
         ├─ Algebra/TensorProduct/Noetherian.lean
         ├─ Algebra/TensorProduct/Reduced.lean
         ├─ RingHom/Fiber/Local.lean
         │      └─ KrullDimension/Fiber.lean
         │              ├─ KrullDimension/GoingDown.lean
         │              ├─ KrullDimension/Fiber/Valuation.lean
         │              └─ Algebra/TensorProduct/Surjective.lean
         │                      └─ TensorProduct/MvPolynomial.lean
         ├─ RingHom/Fiber/Local.lean ─┐
         ├─ ReasLib.Topology/KrullDimension/Local.lean ─┴─ KrullDimension/Relative.lean
         │                                                      └─ KrullDimension/Relative/Transport.lean
         │                                                            └─ KrullDimension/Relative/QuasiFinite.lean
         │                                                                  └─ KrullDimension/Relative/FiniteType.lean
         │                                                                        └─ KrullDimension/Relative/FinitePresentation.lean
         │                                                            └─ KrullDimension/Relative/BaseChange.lean
         ├─ KrullDimension/FiniteType.lean ─┐
         ├─ ReasLib.Topology/KrullDimension/Local.lean ─┐
         ├─ ReasLib.Topology/KrullDimension/Equidimensional.lean ─┴─ KrullDimension/FiniteType/Local.lean
         ├─ EssentialFiniteness/Basic.lean
         │      ├─ EssentialFiniteness/AtPrime.lean
         │      ├─ EssentialFiniteness/Presentation.lean
         │      ├─ EssentialFiniteness/BaseChange.lean
         │      └─ EssentialFiniteness/RingHom.lean
         ├─ Ideal/LocallyNilpotent.lean
         │      └─ DividedPowers/LocallyNilpotent.lean
         ├─ Ideal/Cotangent/Equiv.lean
         │      └─ Ideal/Cotangent/Localization.lean
         ├─ Ideal/IdempotentLifting.lean
         ├─ Ideal/OfDefinition.lean
         │      └─ RegularLocalRing/Parameters.lean
         │              └─ RegularLocalRing/Parameters/Properties.lean
         ├─ LocalProperty.lean
         │      ├─ LocalProperty/FiniteType.lean
         │      └─ Seminormal.lean
         ├─ LocalRing/DimensionOne.lean
         ├─ LocalRing/Branches.lean
         ├─ LocalRing/Unibranch.lean
         ├─ LocalRing/Wedge/Compatibility.lean
         ├─ LocalRing/Wedge/StrictHenselianDvr.lean
         ├─ Regular/Local.lean
         ├─ Localization/BasicOpen.lean
         │      └─ Localization/StandardOpenCover.lean
         ├─ Localization/Ideal.lean
         ├─ Localization/PrimeAvoidance.lean
         ├─ Localization/TensorProduct.lean
         ├─ Localization/TotalQuotient.lean
         ├─ Polynomial/Flat.lean
         ├─ FiniteFree.lean ─┬─ Polynomial/Splitting.lean
         ├─ RingHom/Syntomic/Basic.lean ─┘
         ├─ TensorProduct/MvPolynomial.lean
         ├─ ReasLib.Topology/KrullDimension/Maps.lean
         │      └─ KrullDimension/Maps.lean ─┐
         ├─ KrullDimension/QuasiFinite.lean ─┴─ KrullDimension/Etale.lean
         ├─ Normalization/Basic.lean
         │      └─ Normalization/OneDimensional.lean
         │              ├─ Normalization/OneDimensional/Henselization.lean
         │              ├─ Normalization/OneDimensional/Completion.lean
         │              ├─ Normalization/OneDimensional/BaseChange.lean
         │              └─ Normalization/OneDimensional/DeltaInvariant.lean
         │              └─ Normalization/OneDimensional/Branches.lean
         ├─ Flatness/LocallyFree.lean
         ├─ Flatness/MittagLeffler.lean
         │      └─ Flatness/MittagLeffler/Properties.lean
         ├─ Finiteness/Projective.lean ── Ideal/QuasiRegular/Cotangent.lean
         ├─ DiscreteValuationRing/Extension/Basic.lean
         │      ├─ Ramification.lean
         │      ├─ Residue.lean
         │      ├─ IntegralClosure.lean
         │      └─ Tower.lean
         ├─ Catenary/Basic.lean
         │      ├─ Catenary/Universally.lean
         │      │      ├─ Catenary/Localization.lean
         │      │      │      └─ Catenary/FiniteType.lean
         │      │      │              └─ Catenary/Local.lean
         │      │      └─ Catenary/Quotient.lean
         │      │              └─ Catenary/MinimalPrime.lean
         │      └─ Catenary/DimensionFunction.lean
         ├─ Coherent/Basic.lean
         │      ├─ Coherent/Operations.lean
         │      │      └─ Coherent/ShortExact.lean
         │      ├─ Coherent/FinitePresentation.lean
         │      └─ Coherent/Noetherian.lean
         ├─ CompleteIntersection/Basic.lean
         │      └── CompleteIntersection/CompleteLocal.lean
         │              └── CompleteIntersection/Local.lean
         ├─ Smooth/AtPrime.lean
         │      ├─ Smooth/AtPrime/Fiber.lean
         │      ├─ Smooth/AtPrime/Jacobian.lean
         │      ├─ Smooth/AtPrime/Locality.lean
         │      └─ Smooth/AtPrime/Map.lean
         ├─ Smooth/SingularLocus.lean
         │      └─ Smooth/Resolution.lean
         ├─ Smooth/Locus/BaseChange.lean ── Smooth/AtPrime/FieldExtension.lean
         ├─ Smooth/Localization.lean
         ├─ Smooth/Pi.lean
         ├─ Smooth/QuotientLift.lean
         ├─ Smooth/Standard/{Basic,BaseChange,Linear,Normalized}.lean
         ├─ Smooth/Topological.lean
         │      └─ Smooth/Adic/{Basic,BaseChange,Lifting,Completion}.lean
         ├─ Topology/Adic/Basic.lean
         │      ├─ Topology/Adic/Continuity.lean
         │      └─ Topology/Adic/Complete.lean
         └─ FieldTheory/Separable/Generated.lean
```

## Design Rules

1. **No Chap* imports** — shared lib only imports mathlib and sibling shared lib modules
2. **Namespace-first naming** — `Algebra.GoingDown.krullDim_eq_add_fiberDim` not 130-char names
3. **@[stacks TAG]** on a canonical owner with a unique Stacks source; generic transports retain
   their source tags on chapter-facing companions rather than inventing a misleading tag
4. **Direct canonical names** — rename consumers to the short, layered owner; do not retain
   compatibility aliases unless an external compatibility commitment requires one
5. **Minimal companion API** — each class has basic projections/constructors
6. **Proof debt visible** — sorry only on Prop-valued fields, documented

## Naming Conventions

| Pattern | Example |
|---------|---------|
| Going-Down dimension | `Algebra.GoingDown.krullDim_eq_add_fiberDim` |
| Fiber dimension | `Algebra.FiberDimension.add_krullDim_eq` |
| TFAE results | `Separable.FieldExtension.tfae` |
| Finite-type domain | `Algebra.FiniteType.krullDim_eq_localizationAtMaximal` |
| Finite-projective resolution | `CategoryTheory.ModuleCat.FiniteProjective.HasResolutionLE` in `Algebra/Category/ModuleCat/FiniteProjective/Resolution.lean`; `ModuleCat.HasFinProjResLE` is a transparent compatibility view, and `CategoryTheory.ModuleCat.FiniteProjective.HasResolutionLE.zero_iff` is the canonical length-zero view |

## Global-dimension leaves

- `GlobalDimension/Basic.lean` — uniform projective-dimension bounds and `globalDimension`
- `GlobalDimension/Localization.lean` — localization of uniform bounds
- `GlobalDimension/RegularLocal.lean` — regular-local, residue-field, and finite-global-dimension comparison

## Not in Shared Lib (with reasons)

- `IsRegularRing` — already in mathlib v4.32.0
- `IsFreeResolution` — complex `ChainComplex` setup needs careful design
