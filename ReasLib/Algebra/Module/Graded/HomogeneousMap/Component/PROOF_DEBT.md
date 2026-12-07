# Homogeneous-map component API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.MapsTo.componentMap` | `promote` | This is the concrete `R`-linear map from one source component to the component selected by `degree`.  It is the data owner for componentwise kernels, ranges, and rank-nullity. |
| `GradedModule.MapsTo.componentMap_coe` | `promote` | The named coercion computation rule lets downstream code rewrite to the ambient map without unfolding `codRestrict` or exposing proof fields. |
| `GradedModule.MapsTo.componentMapOfEq` / `_coe` | `promote` | A source degree often normalizes only propositionally, for example `1 +ᵥ (n - 1) = n`; this bridge keeps that arithmetic outside every chapter-specific map definition. |
| `GradedModule.MapsTo.componentMap_castDegree` | `promote` | Global degree-function transport and pointwise component transport must agree; this naturality law prevents dependent target casts from leaking into downstream map equalities. |
| `GradedModule.MapsTo.componentMap_comp` | `promote` | Component consumers use concrete linear maps; this law makes composition functorial without reopening `codRestrict` and subtype proofs at every use site. |
| `GradedModule.MapsTo.componentMap_id` | `promote` | The identity component map is the neutral concrete map for rank, kernel, and category calculations. |
| `GradedModule.MapsTo.smul` | `promote` | A bundled homogeneous scalar is packaged as the canonical `T`-linear map supplied by `DistribSMul.toLinearMap`; choosing `T := R` gives component maps and choosing `T := A`/the acting ring gives power-kernel infrastructure. |
| `GradedModule.MapsTo.smul_apply` | `promote` | This is the computation bridge from the bundled homogeneous-map owner to ordinary scalar multiplication. |
| `GradedModule.MapsTo.pow` | `promote` | Iterating the data and the degree function together avoids reconstructing a separate homogeneous proof for every power. |
| `GradedModule.MapsTo.coe_pow` / `pow_apply` | `promote` | These identify the iterated data with the existing `LinearMap` power, so Mathlib's kernel/range and endomorphism APIs remain the downstream owners. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous` | `promote` | The iterated degree map and ordinary endomorphism power stay synchronized, replacing repeated chapter-local kernel inductions. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous_restrictScalars` | `promote` | The same power-kernel owner is exposed at the weak scalar-restriction boundary used by Chap10 rank and quotient arguments, so consumers do not repeat the power/compatibility bridge. |
| `GradedModule.MapsTo.ker_pow_isHomogeneous_of_linearMap` / `_restrictScalars` | `promote` | Ordinary endomorphism consumers can use the same power-kernel result without manufacturing a proof-bearing `MapsTo` subtype; the restricted-scalar form is a boundary bridge only. |
| `GradedModule.MapsTo.smul_toLinearMap_eq_smul_id` | `promote` | The scalar-action constructor and the familiar `a • LinearMap.id` presentation are equal at the linear-map boundary, so power and kernel APIs can rewrite once instead of rebuilding pointwise extensionality. |
| `LinearMap.codRestrict` / `domRestrict` / `restrictScalars` | `reuse_existing` | Mathlib owns subtype restriction and scalar-change data; this leaf supplies only the homogeneous membership input. |
| `DistribSMul.toLinearMap` | `reuse_existing` | Mathlib's base-linear scalar-action map is the canonical ambient data owner for the generalized `smul` constructor. |

## API design reasons

- `componentMap` keeps `source`, `target`, and `degree` implicit through the bundled `MapsTo` value;
  only the source index `i` is explicit because it selects the component.  The target index is
  computed, so callers cannot accidentally provide inconsistent source/target degrees.
- `map_mem` is owned by the root predicate leaf, not this component leaf, because it has no
  component-map or scalar-action dependency.
- `componentMapOfEq` is a named transport operation, not a chapter alias: its equality argument is
  the only missing information when a calculated target index is propositionally equal but not
  definitionally equal.  The companion coercion theorem makes the transported map as convenient as
  `componentMap`.
- `componentMap_castDegree` connects the root transport owner to the component transport owner.  Its
  right side uses `congrFun h i`, the exact pointwise equality selected by the global degree
  equality, so callers never choose or expose an unrelated dependent cast.
- `componentMap_comp` asks for compatibility instances for each scalar-change boundary, including
  the composite source/target pair.  The latter is not derivable for arbitrary `CompatibleSMul`
  propositions, so it is kept explicit rather than smuggled through a local instance.
- Public computations and the `componentMap` implementation use `MapsTo.toLinearMap`; this keeps
  the component leaf independent of the root subtype's `.1` representation.
- The root `MapsTo` predicate does not require `LinearMap.CompatibleSMul`.  That class appears only
  on `componentMap`, where an `S`-linear map is deliberately viewed as `R`-linear.  This preserves
  the weakest predicate and avoids forcing scalar-tower instances on membership-only consumers.
- `smul` takes a bundled element `a : 𝒜 i`, not separate `a : A` and `a ∈ 𝒜 i`.  The degree and
  membership proof therefore cannot drift apart, and `i` is inferred from the subtype.  The target
  degree is the canonical `i +ᵥ j` supplied by `SetLike.GradedSMul`.
- The acting type `A`, the component scalar ring `R`, and the map-linear ring `T` are separate.  The
  constructor only needs `[DistribSMul A M]`, `[SMulCommClass A T M]`, and
  `[SMulCommClass T R M]`; it therefore supports noncommutative acting monoids and both the
  base-linear and acting-ring specializations without requiring multiplication on `A` or a redundant
  `SMulCommClass R R M` parameter.
- The identity-endomorphism bridge additionally asks for `[SMulCommClass T A M]`.  The linear-map
  scalar action in Mathlib is oriented by the map's coefficient ring, whereas construction of
  `DistribSMul.toLinearMap T M a` uses the opposite orientation; keeping this extra assumption on
  the bridge alone avoids polluting the foundational `smul` constructor and makes the orientation
  visible at the one statement that needs it.
- The former `smul_mem` theorem was removed: it was exactly `SetLike.GradedSMul.smul_mem` with its
  arguments rearranged, so keeping it would create a duplicate public owner.
- `pow f r` follows `degree^[r]` and recursively reuses `MapsTo.id` and `MapsTo.comp`.  Its
  underlying linear map is `MapsTo.toLinearMap f ^ r`, so there is one endomorphism representation and one source of
  truth for power calculations.  The explicit `(S := S)` on the zero branch is an elaboration pin:
  `MapsTo.id` has several implicit scalar parameters, and leaving `S` unresolved makes a long
  dependent recursive result infer the wrong `id` overload.
- No `DecidableEq`, direct-sum decomposition, Noetherian, or polynomial assumption belongs in this
  leaf.  Those enter only when a caller asks for a projection, a homogeneous kernel/range theorem,
  or a finite-rank consequence.
- The definitions are ordinary computable `def`s.  `#print axioms` reports `sorryAx` only through
  Prop-valued membership/proof fields; the underlying maps are explicit `codRestrict`,
  `restrictScalars`, `DistribSMul.toLinearMap`, and recursive composition data exposed through
  `MapsTo.toLinearMap`.  The scalar-action membership field remains an explicit proof unit even
  though Mathlib's `SetLike.GradedSMul.smul_mem` is the eventual proof owner.
- The leaf is separate from `HomogeneousMap.lean` so the foundational predicate stays light, and it
  is separate from quotient and polynomial leaves so downstream users can import exactly this item.
  No ReasLib module imports Chap10.
- `Mathlib.Tactic.CrossRefAttribute` is private command infrastructure for the Stacks tags; it is
  deliberately not part of the component-map module's public mathematical imports.
- `Mathlib.Algebra.GradedMulAction` is public here because `SetLike.GradedSMul` is part of the
  exposed `smul` surface; `Mathlib.Algebra.Module.Submodule.LinearMap` remains private and only
  supplies `codRestrict`/`domRestrict` constructors.  `LinearMap.End` remains public because the
  ordinary endomorphism power is part of the exposed `pow` API.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `componentMap_coe` | Compute `domRestrict` followed by `codRestrict`. |
| `componentMapOfEq_coe` | Transport the preceding computation across the supplied index equality. |
| `componentMap_castDegree` | Compare global degree transport with pointwise target-index transport at the concrete component-map boundary. |
| `componentMap_comp` | Compare the two codRestrict/domRestrict constructions on each source component. |
| `componentMap_id` | Compute the component restriction of `MapsTo.id`. |
| `coe_pow` | Induct over `MapsTo.comp` and the endomorphism power. |
| `pow_apply` | Evaluate the preceding map equality at an ambient element. |
| `ker_pow_isHomogeneous` | Apply the root injective-degree kernel owner to the iterated map and its iterated degree. |
| `ker_pow_isHomogeneous_restrictScalars` | Apply the root scalar-restriction kernel owner to the iterated map; no local scalar instance is introduced. |
| `ker_pow_isHomogeneous_of_linearMap` | Apply the root plain-map kernel owner to the iterated ordinary endomorphism. |
| `ker_pow_isHomogeneous_of_linearMap_restrictScalars` | Apply the preceding bridge after the explicit coefficient change. |
| `smul_apply` | Reduce `DistribSMul.toLinearMap` to scalar multiplication. |
| `smul_toLinearMap_eq_smul_id` | Compare the scalar-action map with the scalar multiple of `LinearMap.id` by extensionality. |
| `smul.property` | Apply Mathlib's `SetLike.GradedSMul.smul_mem` to the bundled scalar and module element. |
