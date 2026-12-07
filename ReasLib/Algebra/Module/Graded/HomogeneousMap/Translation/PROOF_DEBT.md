# Translated homogeneous-map API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.HomogeneousMap.comp` | `promote` | Additive degree translations are the common homogeneous-map surface; this owner reuses the generic degree-function composition instead of rebuilding a second map predicate. |
| `GradedModule.HomogeneousMap.compDegree` / `assocDegree` / `idDegree` | `promote` | The nontrivial degree-function equalities are named once so data definitions contain no inline proof scripts and later arithmetic transports can reuse the same owners. |
| `GradedModule.HomogeneousMap.comp_apply` | `promote` | Downstream calculations should see ordinary linear-map composition without unfolding the equality transport. |
| `GradedModule.HomogeneousMap.comp_assoc` | `promote` | The additive specialization lifts generic map associativity across the two associativity transports, so iterated nonzero-degree consumers do not reopen dependent casts. |
| `GradedModule.HomogeneousMap.id` / `_apply` | `promote` | The degree-zero identity is the neutral translated map used by iteration and category-style consumers. |
| `GradedModule.HomogeneousMap.compZero` / `_apply` | `promote` | Degree-zero composition occurs often enough to deserve a direct surface; it hides only the trivial `0 + 0` transport and shares the same underlying composition. |
| `GradedModule.HomogeneousMap.postcompZero` / `precompZero` | `promote` | A zero-degree map preserves the other map's degree on either side; naming both transports removes repeated `n + 0` and `0 + n` casts from graded-category constructions. |
| `GradedModule.HomogeneousMap.postcompZeroLinear` / `precompZeroLinear` | `promote` | Fixed one-sided composition is an `R`-linear operation on each homogeneous-map component and is consumed directly by total graded Hom constructions. |
| `postcompZero_id` / `precompZero_id` / `compZero_assoc` | `promote` | These are the minimal unit and associativity laws needed by category-style consumers without exposing subtype extensionality or degree transport. |
| `GradedModule.Right.HomogeneousMap` operations | `keep_source` | The right-module namespace remains a useful typed surface, but its reducible map and linear-map bridges now delegate to this generic owner instead of rebuilding proof-bearing subtypes. |
| `GradedModule.MapsTo.comp` / `castDegree` | `reuse_existing` | Root APIs own map composition and degree-function equality transport; this leaf only fixes the additive translation specialization. |

## API design reasons

- The composition result is degree `n + m` for `g` after `f`.  The underlying generic composition
  has degree `(fun i => i + m) ∘ (fun i => i + n)`, and `castDegree` supplies the canonical
  `add_assoc` transport.  Keeping that arithmetic in one owner prevents chapter files from carrying
  propositionally equal degree functions around by hand.
- `compDegree`, `idDegree`, `addZeroDegree`, and `zeroAddDegree` are explicit Prop-valued glue owners.
  They keep the data constructors free of local `by` proofs while exposing the exact arithmetic
  transports that the proof stage must discharge.
- `AddSemigroup ι` is the exact assumption for composition; the identity is placed in a nested
  namespace with `[AddMonoid ι]`.  `compZero` uses that same additive-monoid layer.  No order, ring,
  grading decomposition, or scalar-tower assumption is needed for this data-level API.
- `postcompZero` and `precompZero` are distinct because they normalize different unit laws and have
  different fixed-map variances.  Their linear forms expose the actual structure consumed by total
  Hom modules; they are not theorem wrappers around a chapter-specific calculation.
- `precompZero_id` alone needs source-side `SMulCommClass S R M`, because forming the homogeneous
  identity on the source makes that carrier the target of a `MapsTo` owner.  The postcomposition unit
  law uses only the already-required target compatibility.
- The `Right.HomogeneousMap` specializations are `abbrev`s rather than opaque `def`s.  They preserve
  the established short category-facing names while making the generic Translation declaration the
  unique concrete data owner and improving definitional reduction in downstream linear constructions.
- The leaf uses `MapsTo.toLinearMap` in public equations.  The named projection is stable even
  though the underlying owner is a subtype of a submodule, and it avoids exposing `.1` in every
  downstream statement.
- Component maps, kernels, ranges, and quotient maps remain in their own leaves.  This keeps the
  import surface fine-grained and avoids making a basic translation consumer pay for finite or
  polynomial infrastructure.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `HomogeneousMap.compDegree` | Prove the composite translation equality using associativity of `+`. |
| `HomogeneousMap.comp_apply` | Combine `MapsTo.castDegree_apply` with `MapsTo.comp_apply`. |
| `HomogeneousMap.comp_assoc` | Compare the two additive degree-association transports over the generic `MapsTo.comp_assoc` owner. |
| `HomogeneousMap.assocDegree` | Prove the pointwise additive associativity equality used by dependent `castDegree` transport. |
| `HomogeneousMap.idDegree` | Prove that the identity degree function is translation by zero. |
| `HomogeneousMap.id_apply` | Combine `MapsTo.castDegree_apply` with `MapsTo.id_apply`. |
| `HomogeneousMap.addZeroDegree` | Prove the right-zero degree transport used by `compZero` and `postcompZero`. |
| `HomogeneousMap.zeroAddDegree` | Prove the left-zero degree transport used by `precompZero`. |
| `HomogeneousMap.compZero_apply` | Combine the degree-zero transport with `HomogeneousMap.comp_apply`. |
| `HomogeneousMap.postcompZero_apply` | Compute through the `n + 0 = n` degree transport. |
| `HomogeneousMap.precompZero_apply` | Compute through the `0 + n = n` degree transport. |
| `HomogeneousMap.postcompZero_id` | Lift the left identity of ordinary composition through the degree-preserving transport. |
| `HomogeneousMap.precompZero_id` | Lift the right identity of ordinary composition through the degree-preserving transport. |
| `HomogeneousMap.compZero_assoc` | Compare the two zero-degree transport paths over associative map composition. |
| `HomogeneousMap.postcompZeroLinear.map_add'` | Fixed postcomposition preserves addition on a homogeneous component. |
| `HomogeneousMap.postcompZeroLinear.map_smul'` | Fixed postcomposition preserves the ambient `R`-scalar action. |
| `HomogeneousMap.precompZeroLinear.map_add'` | Fixed precomposition preserves addition on a homogeneous component. |
| `HomogeneousMap.precompZeroLinear.map_smul'` | Fixed precomposition preserves the ambient `R`-scalar action. |

The `comp` and `id` definitions carry explicit map data; only their Prop-valued membership fields
are inherited from the root owner.
