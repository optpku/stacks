# Lemma 10.58.10 integration memory

## Integration decisions

| Source surface | Action | Reason |
| --- | --- | --- |
| `GradedAlgebra.Quotient.grading` | `reuse_existing` | The quotient component family is already owned by the shared graded-algebra quotient API; the chapter must not redefine its carrier. |
| `DirectSum.Decomposition.natToIntGrading` / `natToIntGradingEquiv` / `natToIntDecompose` | `reuse_existing` | The integer extension of the natural polynomial grading is a generic reindexing, now owned by the graded-module leaf with explicit decomposition data. |
| `homogeneousIdealQuotientDegreePiece` | `bridge` | This abbrev only names the source-facing polynomial specialization of `GradedAlgebra.Quotient.grading`; it adds no new carrier or witness. |
| `homogeneousIdealDegreePiece` | `promote` | The intersection of an ideal with one homogeneous piece is a generic `Submodule.comap`/kernel object and should be available outside Hilbert-polynomial proofs. |
| `homogeneousIdealQuotientHilbertFunction` | `promote` | The negative-degree-zero convention and componentwise `Module.finrank` form a reusable integer-valued Hilbert-function owner; the chapter theorem should consume it. |
| `quotientHilbertGrading` / `ambientIntGrading` | `bridge` | These are thin specializations of the shared natural-to-integer family and should remain abbreviations only when they improve source readability. |
| `homogeneous_ideal_quotient_degree_piece_finrank_add_degreePiece` | `promote` | The rank-nullity identity is independent of numerical-polynomial induction and should be stated through the canonical restricted quotient map and its kernel/range. |
| `homogeneousIdealQuotientHilbertFunction_isNumericalPolynomial` | `promote` | Polynomiality of the Hilbert function is the reusable consequence; the sharper nonzero degree bound remains the textbook-facing corollary. |
| `nonzero_homogeneousIdeal_quotientHilbertFunction_degree_bound` | `retain` | The strict degree bound and exceptional `d = 1` branch are the source-specific theorem, after the generic rank and difference APIs are available. |
| `degreeLT_of_multichooseBound` | `remove/reuse_existing` | The historical wrapper is now a direct composition of `IsNumericalPolynomial.degreeLT.multichoose_sub` and `.of_eventually_nonneg_le`; the declaration-free helper facade checks that composition. |
| `IsNumericalPolynomial.degreeLT.multichoose_sub` | `promoted` | The degree drop for a fixed multichoose translate now lives beside the numerical-polynomial degree API, including the zero-shift and low-degree boundary cases. |
| `IsNumericalPolynomial.degreeLT.of_eventually_nonneg_le` | `promoted` | Eventual nonnegative domination is now an independent growth-comparison API; its bound index is inferred from the supplied `degreeLT` proof. |
| `scalar_directsum_component_of_homogeneous_scalar_smul_same` / `_ne` | `bridge/remove` | These are the matching and off-degree computation rules for one homogeneous scalar action.  Their generic content is already shaped by `GradedModule.MapsTo.decompose_apply_of_mem` / `_of_ne`; after scalar multiplication has a reusable homogeneous-map owner, the MvPolynomial wrappers add no mathematics. |
| `scalar_decompose_smul_homogeneous_generator_eq` | `promote/generalize` | This is the convolution rule saying that one target coordinate of `a • m` sees only the uniquely matching scalar coordinate when `m` is homogeneous.  Its owner should be a generic graded-action/decomposition leaf, with the current `ℕ`-on-`ℤ` formula as a specialization. |
| `scalarGradedPiece_eq_bot_eventually_of_irrelevant_eq_bot` | `promote` | Eventual vanishing is the reusable finite-generation base case of Hilbert-Serre, not a step specific to one quotient ideal.  The MvPolynomial specialization belongs beside the shared irrelevant-ideal/Hilbert API. |
| `scalarGradedPiece_finrank_isNumericalPolynomial_of_irrelevant_eq_bot` | `promote` | This is the stable numerical-polynomial corollary of eventual component vanishing; it should consume the promoted vanishing theorem rather than repeat the finite-generator argument. |
| `scalarDegreeOneMulMap` | `replace_by_general_owner` | The concrete data is multiplication by a homogeneous scalar between two components.  ReasLib should first expose a general component map `ℳ j →ₗ[R] ℳ (i +ᵥ j)` from `SetLike.GradedSMul`; degree one and `j = n - 1` are chapter specializations. |
| `GradedModule.MapsTo.componentMap` / `MapsTo.smul` / `MapsTo.pow` | `reuse_existing` | These fine-grained data owners now live in `ReasLib.Algebra.Module.Graded.HomogeneousMap.Component`; they replace the chapter's bespoke component map and kernel-power induction. |
| `scalarDegreeOneMulMap_finrankExact` | `reuse_existing/remove` | Once the component linear map is named, this is exactly `LinearMap.finrank_range_add_finrank_ker`; a second rank-nullity theorem only changes argument spelling. |
| `scalar_decompose_degree_succ_smul_eq` | `bridge/remove` | This is the degree-one coordinate specialization of the generic convolution/projection rule.  It may remain proof-local until that owner lands, but should not become a second shared root API. |
| `scalar_degree_one_mul_kernel_pow_isHomogeneous` | `reuse_existing/bridge` | Powers of scalar multiplication follow the injective translation `n ↦ n + r`; homogeneity of the kernel should be obtained from `GradedModule.MapsTo.ker_isHomogeneous`, not by a new induction over decompositions. |
| `quotient_smul_eq_zero_of_span_singleton_smul_top` | `reuse_existing/bridge` | Mathlib already models `M ⧸ a • ⊤` as `QuotSMulTop a M` and proves `QuotSMulTop.mem_annihilator`; `Submodule.ideal_span_singleton_smul` identifies the chapter's principal-ideal carrier.  Only a source-facing spelling bridge remains. |
| `homogeneousIdealQuotientDegreePiece_moduleFinite` | `reuse_existing/remove` | `quotientGradingRestrictScalars.moduleFinite` already proves finite generation from the ambient component; the chapter should not reconstruct a bespoke surjective map. |
| `Submodule.Intersection.swapEquiv` | `reuse_existing` | ReasLib now owns the canonical equivalence between the two native subtype presentations of an intersection, so the chapter need not compare them only after mapping into the ambient module. |
| `Submodule.Quotient.infEquivKer` / `comapEquivKer` | `reuse_existing` | The generic quotient owner identifies the canonical ambient intersection with the restricted kernel and separately bridges the chapter's existing comap presentation; rank-nullity and finiteness can transport along data rather than ad hoc ambient-image equalities. |
| `Submodule.Intersection.moduleFinite` | `reuse_existing` | Componentwise Noetherian input is sufficient and avoids the stronger repeated pattern `[IsNoetherianRing k]` plus an explicit component-finiteness witness. |
| `nonzero_homogeneousIdeal_quotientHilbertFunction_eventuallyEq_zero_of_eq_one` | `retain` | This is a source-facing endpoint for the exceptional one-variable branch and is naturally derived from the labeled degree-bound theorem. |
| repeated local `DirectSum.Decomposition` / `SetLike.GradedSMul` instances | `refactor` | These instances depend on explicit homogeneous witnesses and should be produced once by named ReasLib owners; downstream proofs should consume component maps or a named decomposition rather than rebuild them at every block. |
| local `S`, `𝒜` notation and named-argument calls | `refactor` | A local notation that shadows a declaration parameter causes parser/elaboration failures at `(𝒜 := ...)`; use a namespace-qualified owner, a non-shadowing notation, or positional arguments at the boundary. |
| local `Module` / `Algebra` / `SMul` constructions for quotient rings | `promote` | Repeated quotient scalar towers are canonical data, not proof-local choices; a shared support owner should expose the induced actions and towers once. |

## API design reasons

- Keep the three scalar layers visible: `k` owns homogeneous component modules, `S` is the polynomial
  ring, and `S ⧸ I` is the quotient carrier.  Replacing a component `Submodule k ...` by a bare
  `Submodule S ...` loses the model used by the graded-module and restricted-scalars APIs.
- The primary finite-dimensional statement should use the restricted quotient map, its `range`, and
  its `ker`; `finrank_add_int` is a downstream coercion bridge, not the root linear-algebra theorem.
- The intersection has two useful native owners: inside the quotient submodule and inside the
  homogeneous component.  `Submodule.Intersection.swapEquiv` owns the carrier swap, while
  `Submodule.Quotient.infEquivKer` starts from the canonical ambient infimum and
  `Submodule.Quotient.comapEquivKer` bridges the quotient-submodule-owned presentation to the
  component-owned quotient kernel.  Keeping these layers separate makes the first carrier API
  reusable without any quotient imports.
- No `[DecidableEq ι]` belongs on the intersection/kernel API: it is pointwise in `i` and performs
  no coordinate selection.  The quotient submodule `P`, component family `𝒜`, and selected index `i`
  remain explicit because they determine the two carriers.
- No quotient-specific `_of_isNoetherian` theorem is needed.  The generic
  `Submodule.Intersection.moduleFinite` takes exactly
  `[IsNoetherian k (𝒜 i)]`; the quotient leaf contributes only the mathematical kernel
  identification.
- A proof-dependent decomposition may remain a named non-global construction when its homogeneity
  witness is genuinely an input.  The local pin then needs a short comment explaining definitional
  equality; repeated pins with the same construction indicate that a support owner is missing.
- Names such as `homogeneousIdealQuotientHilbertFunction_eventually_le_multichoose_difference` are
  source-readable but too long as shared declarations.  In a reusable namespace, expose short
  families such as `hilbert`, `eventually_le`, and `degree_lt` with the object supplied by context.
- The multichoose endpoint must be split by mathematical role.  A binomial-basis lemma proves the
  shifted difference has strict degree `< d - 1`; a separate ordered-growth lemma transfers that
  bound to any eventually nonnegative numerical polynomial below it.  This makes each theorem usable
  without importing graded modules and keeps the labeled chapter bridge source-faithful.
- The growth-comparison theorem should live in `IsNumericalPolynomial` and infer the bound index from
  its `degreeLT` premise.  The multichoose theorem keeps `d` and the positive shift explicit because
  both determine the comparison function; no polynomial-ring dimension or ideal is an argument.
- Every promoted definition should expose concrete carrier/map data first and defer only its Prop
  laws.  In particular, avoid `chooseDecomposition`, existential packages, and private linear maps
  that later consumers must reconstruct.
- For homogeneous scalar multiplication, the reusable data owner comes before its projection laws:
  first construct the component linear map indexed by arbitrary `i` and `j`, then state matching and
  off-degree decomposition theorems.  A public `scalarDegreeOneMulMap` would reverse that dependency
  and hard-code both the polynomial scalar family and the `n - 1` arithmetic.
- The generic component-map namespace should follow the class that supplies the operation (for
  example `SetLike.GradedSMul` or an established graded-module namespace), so names can stay short
  such as `componentMap`, `componentMap_apply`, and `decompose_smul`.  Repeating
  `scalarDirectSumHomogeneous...` in every declaration is a symptom that ownership has not been
  expressed by namespace nesting.
- `a` together with its homogeneous membership proof, and the source component index, genuinely
  determine the component map and remain explicit.  The target index is computed as `i +ᵥ j`; it
  should not be an additional mandatory argument.  The degree-one bridge may infer its source as
  `n - 1` from the requested target `n`.
- `LinearMap.finrank_range_add_finrank_ker` remains the rank-nullity owner.  Componentwise finiteness
  evidence may be passed as an ordinary `hfinite` argument to a thin bridge, but no new global
  finite-dimensional instance or duplicated finrank theorem is justified by the chapter.
- Principal quotient annihilation must reuse `QuotSMulTop.mem_annihilator` through
  `Module.mem_annihilator`, with `Submodule.ideal_span_singleton_smul` as the carrier equality.
  Introducing a new arbitrary-ideal annihilation theorem here would duplicate Mathlib's annihilator
  and colon API; the chapter's `MvPolynomial` and grading assumptions are absent from the bridge.
- A retained principal-ideal bridge should import `Mathlib.RingTheory.QuotSMulTop` directly.  Its
  public statement may keep the source's `Ideal.span {a} • ⊤` spelling, while the proof and all
  downstream algebra use the canonical `QuotSMulTop` owner.
- Local `S` and `𝒜` notation is justified only inside the source-specific projection leaves where the
  full polynomial-ring expressions dominate the proof.  It is deliberately not exported: neither
  token has a career-wide unambiguous meaning.  In the large main file, the `𝒜` spelling must not be
  used where it shadows named arguments such as `(𝒜 := ...)`.
- The localized MvPolynomial grading instances have an explicit search-stability justification in
  the small chapter leaves.  ReasLib's generic APIs should accept the grading family and its
  canonical instances as inputs; globally registering the MvPolynomial instances here would risk
  diamonds and is not part of this refactor.
- `[IsScalarTower k S M]` belongs on the component linear-map construction because it proves
  `k`-linearity of the `S`-action.  Pure membership and matching/off-degree projection statements do
  not need it and should not acquire it merely for a uniform section context.
- The checked `MapsTo.componentMap` candidate needs neither `DecidableEq` nor a decomposition: it
  only restricts the underlying map to `source i` and `target (degree i)`.  Its sole scalar-change
  requirement is `LinearMap.CompatibleSMul M N R S`, placed on this constructor rather than on the
  root `MapsTo` predicate.
- In `MapsTo.componentMap f i`, `source`, `target`, and `degree` are inferred from `f`; only `i` is
  explicit because it selects the actual component map.  The codomain index is computed by `degree`
  and is never supplied independently.
- `MapsTo.smul` takes one bundled scalar `a : 𝒜 i`; its membership proof and degree cannot drift
  apart, and `i` is inferred from the subtype.  It returns the `R`-linear map built by
  `DistribSMul.toLinearMap R M`, requiring only the acting-ring/base-ring compatibility
  `[SMulCommClass S R M]` (plus the root `MapsTo` representation's `[SMulCommClass R R M]`).
  It therefore does not force the acting ring `S` to be central or commutative.
- The target degree in the generic map is `1 +ᵥ (n - 1)`, so a chapter bridge should use
  `GradedModule.MapsTo.componentMapOfEq` with the arithmetic equality to obtain a map into degree
  `n`; rebuilding a bespoke `scalarDegreeOneMulMap` only to perform this transport is unnecessary.
- `MapsTo.pow f r` follows `degree^[r]` and has underlying endomorphism `f.1 ^ r`.  It reuses the
  existing `MapsTo.id` and `MapsTo.comp` data, so powers do not acquire a second homogeneous-map
  representation.  Kernel and range homogeneity then follow symmetrically from the existing
  `ker_isHomogeneous` / `range_isHomogeneous` APIs and injectivity of the iterated degree map.
- The candidate maps are computable `def`s.  Their `sorryAx` audit is confined to Prop-valued
  membership fields supplied by separately named theorem obligations; the underlying linear maps
  are `LinearMap.restrictScalars`/`codRestrict`, `DistribSMul.toLinearMap`, and recursive composition.
- File-private helpers in the current long proof are implementation scaffolding, not candidate
  public API by default.  Only a helper whose statement survives removal of `I`, `MvPolynomial`, or
  the chosen induction branch is promoted to ReasLib.
- The chapter remains a consumer of ReasLib.  No ReasLib import may point back to this file, and the
  chapter facade should use `#check`/small bridge statements to document the chosen owners.

## Deferred proof and environment debt

The intended direct imports are:

- `ReasLib.Algebra.Module.Graded.HomogeneousMap.Component` for component maps, homogeneous scalar
  maps, and iterates;
- `ReasLib.LinearAlgebra.Quotient.Intersection` for the generic restricted quotient
  intersection/kernel equivalence (the graded path is only a tagged facade);
- `ReasLib.Algebra.Module.Submodule.Finite.Noetherian` only in consumers that need the
  componentwise Noetherian finite bridge.

The main file remains a separate proof unit and still has proposition-valued proof debt.  The main
file and the declaration-free numerical-degree facade pass isolated Lean checks in the current
tree.  No full `lake build` was run because unrelated sessions share the build cache.

`MapsTo.componentMap`, `MapsTo.smul`, and `MapsTo.pow` now live in the separate
`HomogeneousMap.Component` leaf, avoiding a write to the concurrently owned root
`HomogeneousMap.lean`.  The component leaf, the generic intersection equivalence, the Noetherian
finite bridge, and the restricted-quotient intersection/kernel leaf all pass isolated Lean checks.
