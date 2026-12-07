# Proof Debt: Tor-Amplitude and Relative Models

The absolute and relative predicates are transparent specializations of the generic derived
tensor owners.  Model conclusions are proposition-valued existential statements, while the
predicate and support bridges are listed separately below.

## Core API design

| API | Design reason |
|---|---|
| `DerivedCategory.HasTorAmplitudeIn` | Specializes the generic monoidal predicate to degree-zero `ModuleCat` test objects, matching the algebraic Tor-amplitude definition. |
| `DerivedCategory.HasFiniteTorDimension` | Keeps the existential interval behind a named proposition used throughout the derived API. |
| `DerivedCategory.HasTorAmplitudeGE`, `HasTorAmplitudeLE` | Expose one-sided bounds independently, since truncation and support arguments often need only one endpoint. |
| `hasFiniteTorDimension_iff` | Makes the existential interval available without forcing clients to unfold an abbreviation. |
| the three `HasTorAmplitudeIn` projection theorems | Convert a fixed interval to finite or one-sided predicates without repeated unfolding. |
| `hasTorAmplitudeGE_iff`, `hasTorAmplitudeLE_iff` | Characterize one-sided bounds by homology vanishing after tensoring degree-zero modules. |
| `ModuleCat.HasTorDimensionLE` | Encodes the standard module convention as the interval `[-d, 0]`. |
| `ModuleCat.HasFiniteTorDimension` | Names existence of a module Tor-dimension bound separately from derived-object finite Tor dimension. |
| `DerivedCategory.HasFiniteTorDimension.of_bounded_of_termwise` | Lifts bounded termwise module bounds to the derived object without exposing a chosen resolution. |

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude` | `hasFiniteTorDimension_iff` | Specialize the generic finite-Tor-dimension interval characterization to `ModuleCat`. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasFiniteTorDimension` | Specialize the generic constructor from a fixed Tor-amplitude interval to finite Tor dimension. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasTorAmplitudeGE` | Project the lower bound from a finite Tor-amplitude interval. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasTorAmplitudeLE` | Project the upper bound from a finite Tor-amplitude interval. |
| `TorAmplitude` | `hasTorAmplitudeGE_iff` | Specialize the generic lower-support criterion to degree-zero module test objects and homology vanishing. |
| `TorAmplitude` | `hasTorAmplitudeLE_iff` | Specialize the generic upper-support criterion to degree-zero module test objects and homology vanishing. |
| `TorAmplitude` | `DerivedCategory.HasFiniteTorDimension.of_bounded_of_termwise` | Combine boundedness with the degreewise finite-Tor condition to obtain finite Tor dimension of the derived image. |
| `TorAmplitude/Termwise` | `HasTorAmplitudeIn.of_isZero` | Show that every tested tensor of a zero derived object is zero and hence lies in every interval. |
| `TorAmplitude/Termwise` | `HasTorAmplitudeIn.of_bounded_of_termwise` | Induct through a finite stupid-truncation range and use distinguished-triangle Tor-amplitude closure. |
| `TorAmplitude/Homology` | `hasTorAmplitudeIn_single_iff` | Identify the degree-`i` single object with a shifted degree-zero object and translate both interval endpoints. |
| `TorAmplitude/Homology` | `HasTorAmplitudeIn.of_isGE_isLE_of_shiftedCohomology` | Induct through canonical truncation triangles over the finite cohomological support range. |
| `TorAmplitude/Homology` | `HasTorAmplitudeIn.of_bounded_of_shiftedCohomology` | Extract finite support bounds from a bounded object and apply the shifted-cohomology criterion. |
| `TorAmplitude/Homology` | `HasTorAmplitudeIn.of_bounded_of_homology` | Convert the source intervals `[a - i, b - i]` to shifted single-object intervals and apply the bounded criterion. |
| `TorAmplitude/Homology` | `HasFiniteTorDimension.of_bounded_of_homology` | Choose one interval covering the finitely many nonzero cohomology modules and apply the bounded criterion. |
| `TorAmplitude/Relative/Model` | `HasTorAmplitudeGEAlong.truncGE_model`, `HasFiniteTorDimensionAlong.exists_flat_model`, `HasFiniteTorDimensionOver.exists_flat_model` | Along a flat ring map, cut a chosen bounded-above relatively flat `A`-model at a lower Tor bound using the canonical `FlatCokernel.ofTorAmplitudeGEAlong` opcycles flatness, the good-truncation support/flatness bridges, and the derived comparison; then specialize to `algebraMap` for the `Over` owner.  Choose an `A`-linear projective-minus model from the upper bound rather than trying to lift an arbitrary `R`-model, which need not carry an `A`-action. |
| `TorAmplitude/Relative` | `hasFiniteTorDimensionAlong_iff`, `hasFiniteTorDimensionOver_iff`, `HasTorAmplitudeGEAlong.isGE`, `HasTorAmplitudeLEAlong.isLE`, `HasTorAmplitudeGEOver.isGE`, `HasTorAmplitudeLEOver.isLE` | Unfold finite Tor dimension after restriction into an interval and use exact faithful restriction of scalars to reflect the lower and upper cohomological support bounds. |
| `TorAmplitude/LocalizationAway` | `HasTorAmplitudeIn.of_finite_localizationAway` | Detect vanishing of every tested homology module on a finite principal-open cover whose generators span the unit ideal, then reflect the fixed Tor-amplitude interval. |
| `TorAmplitude/LocalizationAtPrime` | `HasTorAmplitudeIn.localizationAtPrime_tfae` | Prove the local criterion after restriction along an explicit map by comparing derived tensor tests with their localizations at target primes, then reflect vanishing from all maximal localizations. |
| `TorAmplitude/RestrictionTensor` | `HasTorAmplitudeIn.tensor_restrictScalars` | Add the Tor-amplitude intervals of a `B`-complex and a second `B`-complex viewed over `A`, then identify the result after derived tensor product over `B` and restriction along the explicit map `A →+* B`. |
| `TorAmplitude/Restriction` | `HasTorAmplitudeIn.restrictScalars_of_torDimensionLE`, `HasTorAmplitudeIn.restrictScalars_of_flat` | Transport the derived tensor tests through exact restriction of scalars, using the target module's Tor-dimension bound; the flat theorem is the degree-zero specialization. |
| `TorAmplitude/ModuleExtension` | `ModuleCat.HasFiniteFlatResolutionLengthLE.extendScalars`, `ModuleCat.HasTorDimensionLE.extendScalars` | Transport a finite flat resolution across a flat scalar extension without increasing its length, then pass between the resolution presentation and the module Tor-dimension predicate. |
| `TorAmplitude/GlobalDimension` | `HasWeakDimensionLE.hasTorAmplitudeIn`, `HasWeakDimensionLE.hasFiniteTorDimension_iff_bounded`, `HasGlobalDimensionLE.hasTorDimensionLE`, `HasGlobalDimensionLE.hasTorAmplitudeIn`, `HasGlobalDimensionLE.hasFiniteTorDimension_iff_bounded`, `DerivedCategory.HasTorAmplitudeIn.isZero_homology_of_not_mem` | Relate projective/weak dimension bounds to module Tor dimension, transport the bound to derived tensor tests, and identify finite Tor dimension with bounded cohomology.  No complex, resolution, or comparison morphism is introduced by these proposition-valued statements. |

## Core proof-unit manifest

The following declarations in `ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude.lean`
have body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.hasFiniteTorDimension_iff`
- `CategoryTheory.DerivedCategory.HasTorAmplitudeIn.hasFiniteTorDimension`
- `CategoryTheory.DerivedCategory.HasTorAmplitudeIn.hasTorAmplitudeGE`
- `CategoryTheory.DerivedCategory.HasTorAmplitudeIn.hasTorAmplitudeLE`
- `CategoryTheory.DerivedCategory.hasTorAmplitudeGE_iff`
- `CategoryTheory.DerivedCategory.hasTorAmplitudeLE_iff`
- `CategoryTheory.DerivedCategory.HasFiniteTorDimension.of_bounded_of_termwise`

All four derived predicates and both `ModuleCat` predicates are explicit abbreviations.
Their axiom audit reports inherited `sorryAx` from the generic monoidal Tor-amplitude predicate;
this leaf adds no direct proof field to those proposition-valued abbreviations.
