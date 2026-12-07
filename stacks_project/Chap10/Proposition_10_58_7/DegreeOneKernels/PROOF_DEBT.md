# Degree-one kernel integration memory

## Integration decisions

| Former surface | Action | Reason |
| --- | --- | --- |
| `GradedModule.MapsTo` / `HomogeneousMap` | `reuse_existing` | These are the general degree-map owners from which a degree-one specialization should be derived. |
| `GradedModule.MapsTo.toLinearMap` / `ext` / `castDegree` | `reuse_existing` | The named underlying-map projection, extensionality boundary, and degree-function transport keep the facade independent of subtype implementation details and arithmetic casts. |
| `GradedModule.MapsTo.comp_id` / `id_comp` / `comp_assoc` | `reuse_existing` | Generic map algebra is discharged once in ReasLib, so degree-one proofs do not rebuild equality of proof-bearing subtypes. |
| `GradedModule.HomogeneousMap.comp` / `id` / `compZero` | `reuse_existing` | Additive degree translation composition, the degree-zero identity, and its common zero-degree specialization are shared map infrastructure, not degree-one chapter declarations. |
| `GradedModule.HomogeneousMap.assocDegree` / `comp_assoc` | `reuse_existing` | Nonzero-degree compositions use the generic association transport directly; the chapter does not rebuild dependent degree casts. |
| `GradedModule.MapsTo.ker_isHomogeneous` / `range_isHomogeneous` | `reuse_existing` | The generic owner keeps the primary kernel/range over the acting ring; only the kernel needs degree injectivity, and base-ring `restrictScalars` companions are explicit when needed. |
| `GradedModule.MapsTo.range_isHomogeneous_of_linearMap_restrictScalars` / `ker_isHomogeneous_of_linearMap_restrictScalars` | `reuse_existing` | Plain `LinearMap` callers can cross the same scalar boundary directly, preserving the no-wrapper API and the kernel/range symmetry. |
| `DirectSum.SetLike.IsHomogeneous` (with `Submodule.IsHomogeneous` as an abbrev bridge) | `reuse_existing` | The lower-level predicate supports arbitrary `SetLike` carriers; the Mathlib submodule spelling remains available at source-facing boundaries without creating a second proposition owner. |
| `DistribSMul.toLinearMap` / `GradedModule.MapsTo.smul` | `reuse_existing` | Mathlib owns the base-linear scalar-action map, and ReasLib packages its homogeneous membership without a scalar-only endomorphism wrapper. |
| `GradedModule.MapsTo.componentMapOfEq` / `componentMap_castDegree` | `reuse_existing` | Arithmetic equalities between source and target degrees are transported by the generic component API, whose naturality with global degree transport is explicit rather than hidden in a degree-one definition. |
| `DirectSum.coe_decompose_smul_of_left_mem` / `_of_right_mem` | `reuse_existing` | The scalar-coordinate convolution formulas are now owned by the grading decomposition leaf; the degree-one chapter should supply only its `ℕ ↷ ℤ` fibre arithmetic. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous` | `reuse_existing` | Iterated homogeneous kernels are shared infrastructure, replacing the former source-specific induction. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous_restrictScalars` | `reuse_existing` | The power-level base-scalar bridge is the exact interface needed by component/rank consumers; it avoids a repeated `pow` plus `restrictScalars` transport block. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous_of_linearMap` / `_restrictScalars` | `reuse_existing` | Plain endomorphism callers can state the power-kernel result directly; no proof-bearing `MapsTo` package is required just to reach the generic owner. |
| `GradedModule.MapsTo.smul_toLinearMap_eq_smul_id` | `reuse_existing` | The scalar-action map rewrites to the familiar `a • LinearMap.id` form used by the source, with the extra scalar-commutation orientation isolated to this bridge. |
| `AddAction.nat_vadd_int_point_injective` / `_scalar_injective` | `reuse_existing` | The concrete `ℕ ↷ ℤ` fibre maps are global action facts, so the chapter supplies no local injectivity proof or instance. |
| `Submodule.mapQ_injective_iff` / `_of_comap_le` | `reuse_existing` | Quotient injectivity is grading-free and belongs to the general quotient-map layer. |
| `Submodule.mapQ_surjective_of_surjective` | `reuse_existing` | The semilinear surjectivity companion is part of the same quotient-map layer; the facade recalls it without introducing a degree-one wrapper. |
| `LinearMap.mapQ_ker_pow_injective_iff` / `_iff_eq` / `_of_iSup_eq` | `promote` | These expose respectively the minimal reverse-inclusion test, symmetric successive-kernel stabilization, and the Noetherian supremum bridge for an arbitrary endomorphism, while retaining `Submodule.mapQ` as the canonical data owner. |
| `LinearMap.ker_pow_succ_eq_comap` | `promote` | The exact successive-kernel/comap identity is the reusable algebraic core; the quotient criterion consumes its weaker compatibility projection. |
| Old `degree_one_*` lemmas | `remove` | They hard-coded `ℤ`, `Submodule S M`, and repeated projection proofs; their grading-free quotient content is now owned by the generic `LinearMap` API. |
| `scalar_degree_one_stable_kernel_quotient_injective` / `scalar_degree_one_stable_kernel_package` | `remove` | The first was a scalar-only duplicate of the promoted owner; the second bundled independent stabilization, homogeneity, and injectivity clauses behind an unused existential package. |

## API design reasons

- Kernel/range/quotient exactness should be generalized before a principal degree-one bridge is
  introduced.  This keeps assumptions minimal and avoids another chapter-specific namespace.
- In the canonical model, kernels such as `Submodule.ker` and `Submodule.torsionBy` are first formed
  over the scalar ring acting on `M`; the homogeneous owner keeps that carrier and exposes a named
  `restrictScalars` companion only where a base-ring component API needs it.
- The support file has no local instances and no theorem wrappers; direct users import the generic
  leaves and choose the appropriate scalar base explicitly.
- The scalar-action constructor now keeps its linear ring parameter explicit (`T`):
  `DistribSMul.toLinearMap` supports both the base-linear component map and the acting-ring power
  kernel without a duplicate scalar-only wrapper.
- Public map equations use `MapsTo.toLinearMap` rather than `.1`; this is not cosmetic: the subtype
  has no direct function coercion, and the named projection is the stable downstream API if the
  carrier implementation changes.
- Degree arithmetic is kept in `componentMapOfEq`/`castDegree` and the two named `nat_vadd_int_*`
  injections.  The chapter therefore expresses only its mathematical degree-one specialization,
  not a collection of local `let` or equality-elimination helpers.
- `LinearMap.mapQ_ker_pow_injective_iff` exposes the weakest fixed-stage hypothesis.  The `iSup`
  version is a separate bridge for `LinearMap.eventually_iSup_ker_pow_eq`, so Noetherianity is never
  imposed on the quotient construction or its primary criterion.  The `_iff_eq` companion records
  the standard symmetric stabilization statement and prevents source files from rebuilding the
  automatic forward inclusion at every use.
- The shared helper `LinearMap.ker_pow_le_comap` is intentionally available already for
  `[Semiring R] [AddCommMonoid M]`; only the quotient-map criterion inherits Mathlib's stronger
  `[Ring R] [AddCommGroup M]` boundary.
- No `quotientKerPow` alias is introduced: consumers see the existing `Submodule.mapQ` term, its
  compatibility proof is named, and `Submodule.mapQ_apply` remains the computation theorem.

## Deferred obligations

The promoted `LinearMap` statements carry the remaining power-kernel proof debt in
`ReasLib/LinearAlgebra/Quotient/Map.lean`.  The chapter facade is proof-free; its
source-specific homogeneous projection calculation remains in `ScalarHilbertSerreInduction`
because it depends on the chosen `ℤ`-grading and degree-one scalar.  The direct replacement owners
are recorded in `ReasLib/Algebra/Module/Graded/Decomposition/PROOF_DEBT.md` without modifying that
concurrently maintained proof file.
