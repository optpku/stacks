# Topology Library Architecture

## Overview

The `ReasLib/Topology/` library provides the topological infrastructure for the Stacks
Project formalization. It extends Mathlib's topology/sheaves API with constructions needed for
algebraic geometry that Mathlib does not yet provide.

## Design Principles

1. **Mathematical ownership**: Declarations live under the mathematical concept they belong to,
   not under chapter numbers or source labels.
2. **Fine-grained files**: One concept per file, following the `CategoryTheory/` model.
3. **Proper namespaces**: Use `TopCat.Opens.Subspace`, `TopCat.Presheaf.ExtensionByInitial`,
   `TopCat.Sheaf.ClosedSubset` etc. — not flat 45-character names.
4. **Layered abstraction**: Pure topology (Opens/) → Presheaf-level (Presheaf/) → Sheaf-level (Sheaf/)
5. **Mathlib extension, not duplication**: Import and extend Mathlib's canonical owners.

## Directory Structure

```
Topology/
├── Opens/                          # Pure topology of open subsets (no sheaves)
│   ├── Inclusion.lean              # TopCat.Opens.Subspace: space, inclusion, homOfLE, composition
│   ├── Subspace.lean               # subspaceOpenOfLE, ambient↔subspace passage, overEquivalence
│   └── SectionComparison.lean      # sheaf section comparison: restriction-to-subspace ≅ ambient
│
├── Presheaf/                       # Presheaf-level constructions (before sheaf condition)
│   ├── Cech/Basic.lean             # TopCat.Presheaf Cech complex and functor computation API
│   └── ExtensionByInitial/
│       ├── Basic.lean              # TopCat.Presheaf.ExtensionByInitial: value, map, presheaf
│       ├── Functor.lean            # functoriality of jₚ!
│       └── Properties.lean         # adjunction and full-faithfulness of jₚ!
│
├── Sheaf/                          # Sheaf-level constructions
│   ├── Notation.lean               # shared set-valued `PSh(X)` and `Sh(X)` notation
│   ├── Torsor.lean                 # local-section and neighborhood API for torsors on `TopCat`
│   ├── OpenSubset.lean             # TopCat.Sheaf.OpenSubset: pullback-model restriction for concrete coefficients
│   ├── ExtensionByInitial/
│   │   ├── Basic.lean              # sheaf-level j! = sheafify ∘ jₚ!
│   │   ├── Constant.lean           # finite-fibre lower-shriek constants and Hom/section API
│   │   └── Presentation.lean       # basis generators and canonical-presentation bridge
│   ├── Presentation.lean            # finite basis presentations and compact-open specialization
│   ├── InverseLimit.lean            # canonical entry point for inverse-limit sheaf infrastructure
│   ├── InverseLimit/
│   │   └── FinitePresentation.lean  # finite compact-open presentations descend to finite stages
│   ├── Constructible/
│   │   └── FinitePresentation.lean  # embeddings into finite constructible constant pieces
│   ├── Support/ClosedSubset/         # kernel, functoriality, and adjunction for closed support
│   └── Subset/
│       ├── General.lean            # TopCat.Sheaf.Subset: counit_isIso, fullyFaithful
│       └── Closed.lean             # TopCat.Sheaf.ClosedSubset: stalk vanishing, essImage
│
├── Sheaves/                        # Legacy path (existing well-organized files + shims)
│   ├── OpenSubset.lean             # → shim re-exporting from Opens/*
│   ├── ExtensionByInitial.lean     # → shim re-exporting from Presheaf/ExtensionByInitial
│   ├── Subset.lean                 # → shim re-exporting from Sheaf/Subset/*
│   ├── Basis/                      # (already well-organized, keep)
│   │   ├── Basic.lean              # BasisOpen, basisOpenInclusion
│   │   ├── Cover.lean              # BasisCover, HasUniqueGluing, intersection covers, IsBasisSheaf
│   │   ├── SheafCondition.lean     # isBasisSheaf_iff_isSheaf bridge
│   │   ├── Comparison.lean         # basisSiteSheafComparisonEquiv (Sh(B) ≌ Sh(X))
│   │   ├── Neighborhoods.lean      # BasisOpenNhds, finality
│   │   ├── Extension.lean          # basis → full topology extension
│   │   ├── Cofinal.lean            # cofinal system characterization
│   │   ├── SectionFamilies.lean    # compatible section families
│   │   ├── Stalks.lean             # stalk as colimit over basis neighborhoods
│   │   ├── Algebraic/              # algebraic-structure-valued basis sheaves
│   │   └── Types/                  # type-valued specializations
│   ├── Stalks/
│   │   ├── Filtered.lean           # filteredStalkFunctor, stalkCompIso (excellent, kept)
│   │   └── Pullback.lean           # stalk comparison for pullback sheaves
│   ├── Types/                      # type-valued sheaf specifics
│   │   ├── Constant.lean
│   │   ├── Stalks.lean
│   │   ├── FilterGerm.lean         # filter-germ maps from dependent-function stalks
│   │   ├── Morphisms.lean
│   │   └── Sheafification.lean
│   ├── OpenCover/                  # descent/gluing along open covers
│   │   ├── Gluing.lean             # descent data, cocycle condition
│   │   ├── Morphisms.lean          # gluing morphisms from a cover
│   │   ├── Basis.lean              # gluing on basis covers
│   │   └── Algebraic/Basis.lean
│   ├── Algebraic/                  # algebraic-structure-valued sheaves
│   │   ├── Morphisms.lean          # stalkwise structure-preserving lifting
│   │   └── Sheafification.lean
│   ├── Abelian/
│   │   ├── Sheafification.lean      # canonical `AddCommGrpCat` sheafification
│   │   ├── Over.lean                # one- and two-level abelian slice-site instances on opens
│   ├── ContinuousFunctions/
│   │   ├── Real.lean
│   │   └── Algebra.lean            # CommAlgCat-valued sheaf of functions
│   ├── Pullback/Composition.lean   # (f∘g)^{-1} ≅ g^{-1} ∘ f^{-1}
│   ├── Pushforward/SectionFamilies.lean
│   ├── InverseLimit/               # sheaf systems on inverse limits
│   │   ├── System.lean
│   │   └── PullbackSections.lean
│   ├── Pointwise/                  # pointwise operations
│   │   ├── Product.lean
│   │   ├── Product/Algebraic.lean  # canonical-forget product specialization
│   │   └── DirectSum.lean
│   ├── Ring/Basic.lean
│   ├── Skyscraper.lean
│   ├── Abelian.lean
│   ├── ExtensionByInitialProperties.lean
│   └── OpenSubset/Restriction.lean # TopCat.Opens.Subspace.sheafPullback for arbitrary coefficients
│
├── OpenCover/                      # bases subordinate to covers and locally finite cover APIs
│   ├── Basic.lean
│   └── LocallyFinite.lean
├── Counterexamples/                 # reusable topological and sheaf-theoretic counterexamples
│   └── TwoClosedPoints.lean         # countable generic points, two closed points, tail sheaves
├── Category/TopCat/                # TopCat-specific category constructions
│   ├── Limits/
│   │   ├── Cofiltered.lean          # cofiltered open and compact-open descent
│   │   ├── Recognition.lean         # type-cone plus basis recognition
│   │   └── Compact.lean             # arbitrary compact Hausdorff limiting cones
│   ├── Subset.lean
│   └── StableSubset.lean
└── Spectral/Limit/                 # Spectral space inverse limits (keep as-is)
    ├── Basic.lean
    ├── CompactOpens.lean
    ├── Constructible.lean
    ├── Eventual.lean
    └── Spectral.lean
```

## Reusable Chap05 Topology Layer

The Chapter 5 work is organized by mathematical owner, not by source item.  Families with
several leaves have a short aggregate module at the corresponding top-level path; a one-leaf
owner stays a direct leaf. Downstream code should normally import the narrowest leaf rather than
`ReasLib.Topology`.

```text
Topology/
├── Algebra/
│   └── OpenNormalSubgroup.lean     # order-top API for open normal subgroups
├── Category/
│   ├── TopCat/                     # concrete, subset, stable-subset, and cofiltered-limit API
│   ├── Profinite/                  # unbundled profinite recognition
│   ├── ProfiniteGrp/               # finite and cofiltered finite-limit presentations
│   ├── Stonean/                    # lifts and minimal-cover comparisons
│   ├── GrpTopCat/                  # concrete, limit, and colimit API for `Grp TopCat`
│   └── TopCommRingCat/             # limit and colimit API for `TopCommRingCat`
├── Compactness/                    # compact/closed bridges, closed points, Alexander refinement
├── ConnectedComponents/            # quotient-component sets, clopen descriptions, maps, finiteness, and finite-fiber consequences
├── Maps/                           # equality loci; spectral ranges; open/closed quotient-map transport
├── LocallyClosed/                  # bundled carriers, unions, and local/finite decompositions
├── Constructible/                  # finite unions, local/irreducible criteria, locally closed unions
├── ConstructibleTopology/          # explicit patch-topology, spectral, and profinite criteria
├── Jacobson/                       # closed-point traces, locally closed and local-constructible API
├── NowhereDense/                   # local and map transport for nowhere-dense subsets
├── IrreducibleCloseds/             # restrictions, traces, soberification data and functoriality
├── Sober/                          # generic points, local sobriety, Kolmogorov reflection
├── Noetherian/                     # basic local Noetherianity, compactness, constructible consequences
├── IrreducibleComponents.lean      # canonical component neighbourhoods
├── Catenary.lean                   # codimension intervals and catenarity
├── KrullDimension/                 # local dimension and equidimensionality
├── Specialization/                 # dimension functions and catenary consequences
├── CompactOpen/                    # refinements, directed intersections, and difference diagrams
├── Shrinking/                      # basic, controlled, tuplewise, relative, and prescribed-intersection shrinkings
├── Stratification/                 # partitions, indexed strata, frontier and refinement API
├── Cofinite/                       # basic and pointed cofinite examples
├── ExtremallyDisconnected/         # map and projectivity consequences
└── Spectral/                       # spectral specializations and inverse-limit applications
```

The leaves extend Mathlib's existing `Set`, `Opens`, `CompactOpens`,
`IrreducibleCloseds`, `NoetherianSpace`, `T0Space`, `QuasiSober`, `TopCat`, and
`IsQuotientMap` owners.  They must never import a `stacks_project/ChapXX` file: source labels
remain thin `@[stacks] #check` compatibility surfaces in the chapter.

## High-use Leaf APIs

The aggregate modules are useful for discovery, but consumers should normally import the
narrowest owner below.  These APIs deliberately expose the mathematical construction rather than
the Chapter 6 presentation that first motivated it.

| Need | Direct import | Primary API |
|------|---------------|-------------|
| Set-valued `PSh(X)` / `Sh(X)` notation | `ReasLib.Topology.Sheaf.Notation` | `open scoped TopCat` |
| Torsors on a topological space | `ReasLib.Topology.Sheaf.Torsor` | `CategoryTheory.Sheaf.Torsor.exists_open_nhdsWithin_nonempty_sections`, `locally_nonempty` |
| Open-subspace maps | `ReasLib.Topology.Opens.Inclusion` | `TopCat.Opens.Subspace.inclusion`, `homOfLE`, `space` |
| Extension by an initial object | `ReasLib.Topology.Presheaf.ExtensionByInitial` | `TopCat.Presheaf.ExtensionByInitial.functor` |
| Sheaf extension by an initial object | `ReasLib.Topology.Sheaf.ExtensionByInitial` | `TopCat.Sheaf.ExtensionByInitial.functor` |
| Lower-shriek constant sheaves | `ReasLib.Topology.Sheaf.ExtensionByInitial.Constant` | `TopCat.Sheaf.ExtensionByInitial.Constant.functor`, `obj`, `homEquivSection` |
| Lower-shriek basis generators | `ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation` | `Constant.existsEpiFromBasis`, `basisPresentation_iff_exists` |
| Finite basis sheaf presentations | `ReasLib.Topology.Sheaf.Presentation` | `TopCat.Sheaf.BasisPresentation.IsFinite`, `ind`, `CompactOpenPresentation.IsFinite` |
| Pointwise products of sheaves | `ReasLib.Topology.Sheaves.Pointwise.Product` | `TopCat.Presheaf.PointwiseProduct.presheaf`, `isSheaf` |
| Skyscraper at a point | `ReasLib.Topology.Sheaf.Skyscraper` | `TopCat.Sheaf.Skyscraper.atPoint` |
| Type-valued filter germs | `ReasLib.Topology.Sheaves.Types.FilterGerm` | `TopCat.DependentFunctionStalk.toGerm`, `TopCat.FunctionStalk.toGerm` |
| Open-subspace module restriction | `ReasLib.Algebra.Category.ModuleCat.Presheaf.OpenSubsetExtensionByInitial` | `PresheafOfModules.OpenSubset.ExtensionByZero.CommRing.restriction` |
| Open-cover realization | `ReasLib.Topology.Sheaves.OpenCover.Algebraic.Basis` | `TopCat.Sheaf.OpenCover.basisSheafExtendFunctor` |
| Inverse-limit sheaf systems | `ReasLib.Topology.Sheaf.InverseLimit` | `TopCat.Sheaf.InverseLimit.SheafSystem`, `projectionPushforwardDiagram` |
| Finite-stage descent of compact-open presentations | `ReasLib.Topology.Sheaf.InverseLimit.FinitePresentation` | `TopCat.Sheaf.CompactOpenPresentation.IsFinite.existsFiniteSoberModel` |
| Constructible embedding of a finite presentation | `ReasLib.Topology.Sheaf.Constructible.FinitePresentation` | `TopCat.Sheaf.CompactOpenPresentation.IsFinite.existsConstructibleEmbedding` |
| Closed-subset sections with support | `ReasLib.Topology.Sheaf.Support.ClosedSubset` | `TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor` |
| Two-closed-points tail systems | `ReasLib.Topology.Counterexamples.TwoClosedPoints` | `TopCat.Counterexample.TwoClosedPoints.Tail.sheafFunctor`, `globalSectionsComparison` |
| Subset direct image | `ReasLib.Topology.Sheaf.Subset` | `TopCat.Sheaf.Subset.counit_isIso`, `fullyFaithful` |
| Tuple-controlled shrinking | `ReasLib.Topology.Shrinking.Controlled` | `TopologicalSpace.IsTuplewiseOpenCover` |
| Finite tuplewise shrinking | `ReasLib.Topology.Shrinking.Tuplewise` | `IsOpenCover.exists_finite_tuplewise_shrinking_refinement` with `Fin n` index |
| Locally closed unions | `ReasLib.Topology.LocallyClosed.Union.Basic` | `IsUnionOfLocallyClosed`, pointwise iff, `union`, `inter`, `iUnion`, `sUnion`, `preimage` |
| Finite locally closed unions | `ReasLib.Topology.LocallyClosed.Union.Finite` | `IsFiniteUnionOfLocallyClosed.isUnionOfLocallyClosed` |
| Jacobson closed-point traces | `ReasLib.Topology.Jacobson.ClosedPoints` | `finiteUnionTraceEquiv h`, trace computation/spec lemmas |
| Constructible closed-point traces | `ReasLib.Topology.Jacobson.Constructible` | `constructibleTraceEquiv h`, trace computation/spec lemmas |
| Stable subspace diagrams | `ReasLib.Topology.Category.TopCat.StableSubset` | diagram/map and inclusion/app `[simp]` computations |
| Limit recognition from a type cone and basis | `ReasLib.Topology.Category.TopCat.Limits.Recognition` | `TopCat.Cone.isLimit_of_forgetIsLimit_of_preimageBasis`, identity-homeomorphism and cone-iso API |
| Compact arbitrary limit cones | `ReasLib.Topology.Category.TopCat.Limits.Compact` | `TopCat.IsLimit.compactSpace_of_compactSpace_t2Space` |
| Minimal Stonean covers | `ReasLib.Topology.Category.Stonean.Minimal` | `MinimalStoneanCover.stoneanIso`, `stoneanIso_hom_fac`, `iso` |
| Finite stratification refinement | `ReasLib.Topology.Stratification.Refinement` | `FiniteStratification.{u, 0}`, `IsFiniteGoodRefinement` |
| Profinite group presentations | `ReasLib.Topology.Category.ProfiniteGrp.Recognition` | `CofilteredFiniteLimitPresentation.ofCompactTotallyDisconnected` |

Short nested namespaces are intentional here: they make the owner visible while avoiding
source-derived declaration names and unnecessary explicit category or coefficient parameters.

The `Support/ClosedSubset/Pointed` aggregate is a thin recall facade over the `Kernel`, `Functor`,
and `Adjunction` leaves.  The closed subset `Z` and its proof `hZ : IsClosed Z` stay explicit
geometric inputs; only intrinsic or objectwise categorical facts (such as
`functorIsRightAdjoint hZ` and the named `IsIso` instances) are registered.  The functor,
adjunction, and exactness APIs remain named declarations rather than ambient instances, since a
global closed-subset or exactness choice would be noncanonical and would pollute typeclass search.

Finite compact-open presentations deliberately specialize
`GrothendieckTopology.Basis.finiteSheafPresentation`, hence ultimately
`Functor.finiteCoequalizerPresentation`.  A finite lower-shriek constant fibre is a finite
coproduct of the singleton/representable generator; it is a source-facing view, not a second
presentation owner.  This choice lets inverse-limit descent and constructible embedding consume
the same property without importing Chapter 17.

## Namespace Conventions

| Old flat name | New namespaced name |
|---------------|-------------------|
| `openSubsetSpace U` | `TopCat.Opens.Subspace.space U` |
| `openSubsetInclusion U` | `TopCat.Opens.Subspace.inclusion U` |
| `openSubsetHomOfLE h` | `TopCat.Opens.Subspace.homOfLE h` |
| `openSubsetIntersectionLeftInclusion` | `TopCat.Opens.Subspace.infLeftInclusion` |
| `openSubsetTripleFirstInclusion` | `TopCat.Opens.Subspace.tripleFirst` |
| `openSubsetPresheafExtensionByInitialObject` | `TopCat.Presheaf.ExtensionByInitial.functor` |
| `openSubsetSheafExtensionByInitialObject` | `TopCat.Sheaf.ExtensionByInitial.functor` |
| `subsetSheafPushforward_counit_isIso` | `TopCat.Sheaf.Subset.counit_isIso` |
| `closedSubsetSheafPushforward_stalk_isTerminal_of_not_mem` | `TopCat.Sheaf.ClosedSubset.stalk_isTerminal_of_not_mem` |

## Notation

| Notation | Definition | Module |
|----------|-----------|--------|
| `jₚ! U` | `TopCat.Presheaf.ExtensionByInitial.functor U` | Presheaf/ExtensionByInitial/Functor |
| `j! U` | `TopCat.Sheaf.ExtensionByInitial.functor U` | Sheaf/ExtensionByInitial/Basic |
| `j![U, S]` | `TopCat.Sheaf.ExtensionByInitial.Constant.obj U S` | Sheaf/ExtensionByInitial/Constant (`open scoped TopCat`) |

## Migration Guide

All old import paths continue to work via backward-compatibility shims. The shims re-export
everything from the new locations and provide `@[deprecated]` aliases for renamed declarations.

For new code:
- Import `ReasLib.Topology.Opens` for open-subset infrastructure
- Import `ReasLib.Topology.Presheaf.ExtensionByInitial` for `jₚ!`
- Import `ReasLib.Topology.Presheaf.Cech` for Cech complexes of abelian presheaves on opens
- Import `ReasLib.Topology.OpenCover.LocallyFinite` for locally finite indexed open covers
- Import `ReasLib.Topology.Sheaf.ExtensionByInitial` for `j!`
- Import `ReasLib.Topology.Sheaf.ExtensionByInitial.Constant` for the reusable scoped notation
  `j![U, S]` and its Hom/section equivalence
- Import `ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation` for lower-shriek basis generators
  and their bridge to the canonical finite-presentation property
- Import `ReasLib.Topology.Sheaf.Presentation` for finite basis presentations and the compact-open
  specialization
- Import `ReasLib.Topology.Sheaf.Notation` and `open scoped TopCat` for set-valued `PSh(X)` and
  `Sh(X)`
- Import `ReasLib.Topology.Sheaf.Torsor` for local torsor sections on the opens site of a
  topological space
- Import `ReasLib.Topology.Sheaf.OpenSubset` for pullback-model open-subspace restriction under
  the concrete-coefficient hypotheses used by `TopCat.Sheaf.pullback`
- Import `ReasLib.Topology.Sheaf.Skyscraper` for the project-facing classical skyscraper
  construction `TopCat.Sheaf.Skyscraper.atPoint`
- Import `ReasLib.Topology.Sheaves.OpenSubset.Restriction` for arbitrary-coefficient open-subspace
  sheaf restriction and its composition comparisons
- Import `ReasLib.Topology.Sheaves.OpenCover.Algebraic.Basis` for the explicit functorial
  realization of algebraic gluing data on an open cover
- Import `ReasLib.Topology.Sheaf.InverseLimit` for compatible sheaf systems and their
  projection-pushforward diagrams on inverse limits
- Import `ReasLib.Topology.Sheaf.InverseLimit.FinitePresentation` for the finite compact-open
  presentation property and its finite-sober-stage model
- Import `ReasLib.Topology.Sheaf.Constructible.FinitePresentation` for the corresponding finite
  constructible embedding
- Import `ReasLib.Topology.Sheaves.Types.FilterGerm` for filter-germ maps out of type-valued
  stalks
- Import `ReasLib.Topology.Counterexamples.TwoClosedPoints` for the parameterized tail-sheaf
  counterexample on the two-closed-points space
- Import `ReasLib.Topology.Sheaf.Subset` for subset pushforward theory
- Import `ReasLib.Topology.Sheaves.Basis.Cover` for basis sheaf condition
- Import `ReasLib.Topology.Maps.OpenQuotient` for quotient-map subset transport
- Import `ReasLib.Topology.Maps.Spectral` for retrocompact ranges of spectral maps
- Import `ReasLib.Topology.Compactness.ClosedPoints` for compact-space closed points
- Import `ReasLib.Topology.Compactness.Alexander` for finite-refinement subbasis arguments
- Import `ReasLib.Topology.ConnectedComponents.Clopen` for clopen connected-component criteria
- Import `ReasLib.Topology.ConnectedComponents.Set` for the representative-independent subset
  `ConnectedComponents.set`
- Import `ReasLib.Topology.ConnectedComponents.Finite` for compact/open-component finiteness
- Import `ReasLib.Topology.ConnectedComponents.Maps` for transport of a connected component into
  the preimage of a target connected component along a continuous map
- Import `ReasLib.Topology.Category.Profinite.Recognition` for an unbundled profinite-space model
- Import `ReasLib.Topology.Category.ProfiniteGrp.Recognition` for finite discrete group-limit
  presentations
- Import `ReasLib.Topology.Category.Stonean` for Stonean lift and minimal-cover comparisons
- Import `ReasLib.Topology.Algebra.OpenNormalSubgroup` for the canonical top element and order API
  on open normal subgroups
- Import `ReasLib.Topology.Shrinking.PrescribedIntersections` when a shrinking must retain
  specified finite intersections
- Import `ReasLib.Topology.CompactOpen.Refinement` for finite compact-open refinement data
- Import `ReasLib.Topology.Constructible.LocallyClosedUnion` for constructible local unions of
  locally closed subsets
- Import `ReasLib.Topology.ConstructibleTopology.Spectral` for patch-topology spectral criteria
- Import `ReasLib.Topology.Jacobson.LocallyConstructible` for local closed-point trace transport
- Import `ReasLib.Topology.Noetherian.Basic` for local Noetherianity before importing its
  compactness or constructible consequences
- Import `ReasLib.Topology.Stratification.Refinement` for finite good refinement statements
- Import `ReasLib.Topology.Constructible.Specialization` for constructible stability
- Import `ReasLib.Topology.IrreducibleCloseds.Soberification.Functoriality` for soberification
- Import `ReasLib.Topology.Specialization.Dimension.Catenary` for dimension-function catenarity
- Import `ReasLib.Topology.CompactOpen.Intersection` for directed compact-open limits
- Import `ReasLib.Topology.Shrinking.Controlled` for the condition shared by strong and relative
  tuplewise shrinkings
- Import `ReasLib.Topology.LocallyClosed.Union.Basic` when only arbitrary locally closed unions
  are needed; add `Union.Finite` only for the finite-to-arbitrary bridge
- Import `ReasLib.Topology.Jacobson.ClosedPoints` or `.Constructible` for trace equivalence
  factories; supply the corresponding `Set.BijOn` proof explicitly
- Import `ReasLib.Topology.Category.TopCat.StableSubset` for stable-subset diagrams and their
  ambient inclusion computations
- Import `ReasLib.Topology.Category.TopCat.Limits.Cofiltered` only for cofiltered open or
  compact-open descent
- Import `ReasLib.Topology.Category.TopCat.Limits.Recognition` to recognize a `TopCat` limit
  from a limiting type cone and a preimage basis
- Import `ReasLib.Topology.Category.TopCat.Limits.Compact` for compactness of an arbitrary
  compact Hausdorff limiting cone
- Import `ReasLib.Topology.Category.Stonean.Minimal` for comparison lifts and categorical
  isomorphisms of minimal Stonean covers
- Import `ReasLib.Topology.Category.ProfiniteGrp.Recognition` for concrete cofiltered finite
  group-limit presentations

## What Mathlib Provides vs. What We Add

### Mathlib owns (we import, not duplicate):
- `TopCat.Presheaf`, `TopCat.Sheaf` (core definitions)
- `TopCat.Presheaf.stalk`, `TopCat.Presheaf.stalkFunctor`
- `Opens.grothendieckTopology`, `IsCoverDense`, `IsDenseSubsite`
- `TopCat.Sheaf.pullback`, `TopCat.Sheaf.pushforward`
- `IsFlasque`, `Skyscraper`
- `Set`, `Opens`, `CompactOpens`, `IrreducibleCloseds`, `NoetherianSpace`
- `T0Space`, `QuasiSober`, `IsOpenMap`, `IsClosedMap`, `IsQuotientMap`

### We provide (genuine gaps):
- Basis sheaf theory (element-level condition + site comparison)
- Extension by initial object (j_! functor)
- Open-subset section comparison infrastructure
- Gluing/descent along open covers (topology-specific)
- Pullback composition coherence
- Filter-germ maps from dependent-function stalks
- Sheaf systems on inverse limits
- A parameterized two-closed-points tail-sheaf counterexample
- Spectral-space limit theorems
- Subset pushforward full faithfulness with section-level formulas
- Local Noetherianity, catenarity, and topological dimension-function transport
- Soberification and Kolmogorov-reflection computation surfaces on `IrreducibleCloseds`
- Directed compact-open intersection and difference limit constructions

## Future Work

- [x] Split monolithic files (OpenSubset, ExtensionByInitial, Subset) into fine-grained modules
- [x] Create canonical aggregators for all subsystems (OnBasis, Gluing, Types, Algebraic, etc.)
- [x] Add `Sheaf/Flasque.lean` wrapping and extending Mathlib's `IsFlasque`
- [x] Backward-compat shims for all old paths
- [ ] Add `Sheaf/Cohomology/Bridge.lean` connecting to site-theoretic cohomology (requires Mathlib research)
- [ ] Eliminate backward-compat shims once all consumers are updated to new paths
- [ ] Contribute generic section-level computation rules upstream to Mathlib:
  - `Sheaf.pullbackPushforwardAdjunction.unit_app_section`
  - `Sheaf.stalkPullbackIso_germ`
  - `stalkFunctor_map_toSheafify_germ`

## Check Notes

- New leaves are checked independently with `lake lean <path>`.
- The aggregate modules are intentionally import-only and should stay small.
- This refactor does not require a repository-wide build as part of its validation.
- `Opens/Inclusion.lean`: verified `homOfLE` must be fully qualified in compat section
  (ambiguity with `CategoryTheory.homOfLE` when both namespaces are open)

## Two-closed-points audit (2026-08)

`Counterexamples/TwoClosedPoints/Basic.lean` owns the concrete carrier and topology
(`Point`, `space`, the two closed points, tail opens, discreteness, and `compactSpace`).
`Counterexamples/TwoClosedPoints/Sheaf.lean` is the next layer: for an explicit coefficient
`A : AddCommGrpCat` it owns the tail presheaves/sheaves, the filtered diagram
`Tail.sheafFunctor`, and the named comparison `Tail.globalSectionsComparison`. The failure theorem
is a source-facing consequence of that comparison, while `restrict_*`, index maps, stalk
computations, and skyscraper identifications are reusable proof infrastructure and are not
separately attributed to the source.

The coefficient object remains an explicit parameter: the construction is intended to be reused
for any additive coefficient object, with the Stacks example obtained by specializing to
`AddCommGrpCat.of ℤ`. Likewise the comparison is a named morphism rather than an existential
statement, because downstream arguments need to compose it and ask for `IsIso`; hiding it behind
an `∃`/`Nonempty` package would destroy that API. The aggregate module now provides a compact,
source-labelled `@[stacks] #check` surface through the standalone `StacksCheckRecall` extension;
declaration-level tags stay on the `Basic`/`Sheaf` owners, and implementation bridges remain
untagged. Reuse score: **A** for the parameterized diagram/comparison API, **B** for the explicit
two-closed-points topology (useful as a counterexample template), and **C** for the integer-valued
Chapter 17 facade.

The source label is `Remark 17.22.9 (01BT)`; the nearby Chap17 17.18 duality examples use a
different owner and do not import this counterexample. Keeping this distinction explicit avoids
accidentally assigning 01BT to unrelated duality infrastructure.
