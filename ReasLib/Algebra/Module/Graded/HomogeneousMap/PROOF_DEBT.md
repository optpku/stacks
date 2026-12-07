# Homogeneous-map API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.MapsTo` / `HomogeneousMap` | `promote` | These predicates are grading-index APIs, independent of any one chapter or polynomial model. |
| `GradedModule.MapsTo.toLinearMap` | `promote` | The subtype carrier has no automatic function coercion; a named projection keeps public statements independent of `.1` while exposing the canonical underlying map. |
| `GradedModule.MapsTo.ext` | `promote` | Equality of bundled maps should be checked at the underlying linear-map boundary; this avoids proof-field and subtype-carrier rewrites in later composition laws. |
| `GradedModule.MapsTo.comp_id` / `id_comp` / `comp_assoc` | `promote` | The bundled maps form the expected composition calculus; naming its laws prevents every downstream category or iteration layer from repeating subtype extensionality. |
| `GradedModule.MapsTo.map_mem` | `promote` | Membership elimination depends only on the root predicate and is useful to ordinary `SetLike` consumers; it therefore belongs in this light leaf rather than the component-map leaf. |
| `GradedModule.MapsTo.castDegree` / `_apply` | `promote` | Degree functions often agree only propositionally after arithmetic normalization.  One generic transport owner prevents every homogeneous consumer from introducing its own equality cast. |
| `HomogeneousMap/Translation` | `promote` | The additive-translation composition layer is kept as a narrow import so users of arbitrary degree functions do not pay for `AddSemigroup`-specific conveniences. |
| `GradedModule.MapsTo.decompose_apply_of_mem` / `_of_ne` | `promote` | Matching and off-degree projection formulas are the fine-grained glue needed before range/kernel arguments. |
| `GradedModule.MapsTo.decompose_apply_eq` | `promote` | The bundled arbitrary-degree projection-commutation theorem is the shared proof infrastructure for kernels and component maps; identity-degree chapter lemmas can specialize it. |
| `GradedModule.MapsTo.ker_isHomogeneous` / `_of_linearMap` | `promote` | The primary kernel owner stays over the acting ring `S` and requires exactly degree injectivity; the plain-map bridge preserves the same source-facing condition without a wrapper package. |
| `GradedModule.MapsTo.ker_isHomogeneous_restrictScalars` | `promote` | This thin companion changes only the coefficient ring at the boundary where finite-dimensional or quotient APIs need an `R`-submodule. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous` | `promote` | Iterating the degree and map together removes chapter-local induction for powers while retaining the S-primary kernel owner. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous_restrictScalars` | `promote` | This is the power-level boundary companion needed by finite-dimensional consumers; it keeps the weak `CompatibleSMul` interface and avoids forcing a scalar tower merely to state a kernel. |
| `GradedModule.MapsTo.range_isHomogeneous` / `_of_linearMap` | `promote` | A range is homogeneous for any degree function: target projections are images of the finite sum of matching source components, so injectivity is not an assumption. |
| `GradedModule.MapsTo.range_isHomogeneous_restrictScalars` | `promote` | Base-scalar range membership is exposed only as a boundary bridge, parallel to the kernel companion. |
| `GradedModule.MapsTo.range_isHomogeneous_of_linearMap_restrictScalars` / `ker_isHomogeneous_of_linearMap_restrictScalars` | `promote` | Plain-map consumers get the same base-scalar boundary as bundled maps; `CompatibleSMul` is required only for the explicit coefficient change, not for the homogeneous mapping condition. |

## API design reasons

- `Function.Injective degree` is required only for kernels and projection commutation.  It prevents
  different source components from cancelling in one target component, while a range theorem needs
  no injectivity because all matching source components can be summed before applying the map.
- The two projection lemmas do not require a source decomposition: they only inspect one homogeneous
  input and the target decomposition.  This keeps them usable for maps out of a single component and
  avoids forcing an ambient direct-sum structure earlier than necessary.
- The source and target decompositions are explicit instance inputs because the result is about their
  component projections; no global decomposition instance can be inferred from a chosen map.
- `LinearMap.CompatibleSMul M N R S` is explicit at the bridge boundary.  It lets callers use the
  canonical `IsScalarTower` instance when available without rebuilding `letI` blocks, while still
  supporting non-algebraic compatible scalar actions.
- The carrier predicate keeps `S` explicit because the source/target submodule families do not
  determine the acting linear-map ring; derived membership and identity lemmas make `S` implicit
  once a map is present, reducing forced arguments at ordinary use sites.
- `MapsTo.toLinearMap` is a named, reducible projection because a `MapsTo` value is a subtype of a
  submodule and Lean does not insert a function coercion through that subtype.  Public equations use
  this name; implementation bodies may still use the raw carrier projection.
- `castDegree` is equality transport at the degree-function layer, not a second map owner.  Its
  reducible definition preserves the underlying linear map and makes arithmetic reindexing a single
  reusable operation.
- The identity and associativity laws live on arbitrary degree functions, where function composition
  normalizes without additive arithmetic.  Translation-specific leaves can reuse these laws after
  one `castDegree`, rather than owning a second proof of ordinary linear-map associativity.
- The primary kernels and ranges are returned over the map ring `S`, since `IsHomogeneous` observes
  carriers and should not choose the later dimension/quotient coefficient ring.  The
  `restrictScalars` companions preserve the standard base-ring workflow without forcing
  `LinearMap.CompatibleSMul` on membership-only consumers.
- `MapsTo.smul` (in the component leaf) keeps the acting ring `T` separate from the component ring
  `R`; this is why the bundled kernel API can be instantiated directly for an S-linear scalar-action
  map as well as for a base-linear component map.
- `Mathlib.Tactic.CrossRefAttribute` is imported privately because it only registers the command
  metadata used by the source tags; exporting it would make every consumer inherit a non-mathematical
  tactic dependency.

## Deferred obligations

The following table is the exact statement-stage proof-unit manifest.  Every non-`Prop` field of a
data owner is explicit; the deferred tokens occur only in submodule laws, membership equivalences,
and naturality/coercion propositions.

| Proof unit | Obligation and design reason |
| --- | --- |
| `MapsTo.zero_mem'` | Zero maps each source component into the target; required to make the componentwise predicate a reusable `Submodule`. |
| `MapsTo.add_mem'` | Addition preserves componentwise mapping; this keeps ordinary map algebra available without a second predicate. |
| `MapsTo.smul_mem'` | Base-ring scalar multiplication preserves the condition; this is the closure law behind the `MapsTo` carrier. |
| `mem_mapsTo_iff` | Expose the carrier predicate in ambient element form so callers need not inspect the subtype implementation. |
| `mem_homogeneousMap_iff` | Specialize the generic degree-function predicate to translation by `k`, preserving the source-facing homogeneous notation. |
| `MapsTo.map_mem` | Unpack one component membership without exposing the submodule carrier implementation. |
| `MapsTo.ext` | Reduce equality of bundled maps to equality of their named underlying linear maps. |
| `MapsTo.castDegree_apply` | Compute degree transport through the named underlying-map projection. |
| `MapsTo.comp` | Prove membership after composing the two explicit underlying linear maps; the composite degree is `degree' ∘ degree`. |
| `MapsTo.comp_apply` | Compute the composite owner on an ambient element, allowing downstream maps/ranges to use Mathlib's ordinary composition API. |
| `MapsTo.id` | Package the identity linear map with the identity degree function as the neutral object for iteration and composition. |
| `MapsTo.id_apply` | Expose the identity computation without unfolding the bundled predicate. |
| `MapsTo.comp_id` | Establish the right unit law at the bundled boundary; the source action compatibility is required exactly because `MapsTo.id` packages that source as a target family. |
| `MapsTo.id_comp` | Establish the left unit law without adding any source-side compatibility assumption. |
| `MapsTo.comp_assoc` | Lift ordinary linear-map associativity through the degree-following subtype for four independently-universed carriers. |
| `MapsTo.decompose_apply_of_mem` | The matching target projection recovers a homogeneous image; this is the basic projection bridge for component calculations. |
| `MapsTo.decompose_apply_of_ne` | Off-degree target projections vanish; keeping it separate makes the common zero case a direct rewrite. |
| `MapsTo.decompose_apply_eq` | Expand both direct sums and use degree injectivity to isolate the matching source component. |
| `MapsTo.ker_isHomogeneous` | Apply the projection-commutation infrastructure to a zero image; the result is the acting-ring kernel. |
| `MapsTo.ker_isHomogeneous_restrictScalars` | Transport the same carrier statement through the canonical scalar restriction. |
| `MapsTo.range_isHomogeneous` | Project a range representative and sum the finitely many source components in the target fibre; no injectivity is used. |
| `MapsTo.range_isHomogeneous_restrictScalars` | Transport the range carrier to the base coefficient ring for downstream finite/quotient APIs. |
| `MapsTo.range_isHomogeneous_of_linearMap` | Thin bridge from an unbundled linear map plus `Set.MapsTo` evidence, without a duplicate bundled owner or compatibility instance. |
| `MapsTo.range_isHomogeneous_of_linearMap_restrictScalars` | Apply the plain range bridge after the explicit `LinearMap.restrictScalars` boundary. |
| `MapsTo.ker_isHomogeneous_of_linearMap` | Plain-map kernel bridge with the exact injective-degree condition. |
| `MapsTo.ker_isHomogeneous_of_linearMap_restrictScalars` | Apply the plain kernel bridge after the explicit scalar restriction. |
| `MapsTo.decompose_apply_eq_of_linearMap` | Degree-preserving maps commute with matching projections; this is the identity-degree specialization used by ordinary graded morphisms. |

The carrier predicate and all underlying linear maps remain explicit; no map or witness is hidden
behind `sorry`.
