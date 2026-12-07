# Natural-to-integer grading API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `DirectSum.Decomposition.natToIntGrading` and its branch lemmas | `promote` | Extending a natural internal grading by bottom in negative degrees is a reusable carrier construction. |
| `natToIntGradingEquiv` | `promote` | Natural components are definitionally the corresponding integer components; the equivalence therefore needs no decomposition instance or chosen witness. |
| `natToIntComponentMap` / `natToIntLift` / `natToIntLift_lof` | `promote` | The component inclusion, its `DirectSum.toModule` extension, and the summand computation rule are explicit linear data owners, so downstream code can reuse the reindexing without unpacking a chosen decomposition. |
| `natToIntDecompose` / `natToIntGradingDecomposition` | `promote` | The instance packages a named concrete decomposition map and two separately named inverse laws; it never hides `decompose'` behind a whole-instance placeholder. |
| `natToIntDecompose_component` / `_component_coe` / `_component_ne` / `_component_neg` | `promote` | The general coordinate theorem supports explicit rewriting; matching, off-diagonal, and negative homogeneous cases are the stable simp surface. |
| `decompose_natToInt` | `promote` | This bridge identifies Mathlib's canonical `DirectSum.decompose` spelling with the named explicit map without exposing class fields. |
| `natToIntGrading_gradedSMul` | `promote` | The graded-action transport is independent of any chapter-specific scalar algebra; as a priority-`100` named instance it removes repeated local forwarding instances while allowing source-specific owners to win search. |
| `DirectSum.natToIntGrading` (carrier-level sibling) | `bridge/legacy` | Existing associated-graded consumers use the range-of-`lof` carrier model.  It remains a separate owner for now; new family-level code should use this leaf and should not acquire a second decomposition witness through the sibling's `chooseDecomposition` instance. |
| `ProjectiveSpace.gradedPiece` | `reuse_existing` | Its integer-indexed family is now a transparent specialization of `natToIntGrading (ProjectiveSpace.grading R n)` and retains only projective-space-named branch and multiplication APIs. |
| `Mathlib.Algebra.DirectSum.Decomposition` import | `reuse_existing` | This is the canonical owner of `DirectSum.toModule`, `decomposeLinearEquiv`, `coeLinearMap`, and `Decomposition.ofLinearMap`; no separate submodule-equivalence import is needed. |
| `Mathlib.Algebra.GradedMulAction` import | `reuse_existing` | The class is defined by Mathlib; this leaf imports it directly instead of rebuilding or locally declaring a graded-action interface. |
| `DirectSum.toModule` | `reuse_existing` | Mathlib's linear direct-sum universal property is the correct owner; using `DFinsupp.liftAddHom` directly would recover only an additive map and force duplicate scalar-linearity laws. |
| `DirectSum.decomposeLinearEquiv` / `coeLinearMap` / `Decomposition.ofLinearMap` | `reuse_existing` | These are Mathlib's canonical decomposition and recomposition owners; the promoted maps only transport them across the integer reindexing. |

## API design reasons

- This owner carries both `00K8` and `00K3` provenance.  The construction is used by the
  Hilbert--Samuel/numerical-polynomial path (`00K8`) and by the polynomial-quotient Hilbert
  function in Chap10 Lemma 10.58.10 (`00K3`); the two tags document reuse of one mathematical
  owner rather than creating two source-shaped copies.
- Negative degrees are represented by the canonical bottom submodule, so no chosen zero witness or
  local notation is exposed.
- The namespace `DirectSum.Decomposition` deliberately distinguishes this family-level transport
  from the older carrier-level `DirectSum.natToIntGrading` API.  The former accepts arbitrary
  submodule families and an existing decomposition; the latter owns the concrete `lof`-range
  grading on a direct-sum carrier.  Keeping those owners separate avoids silently changing the
  carrier model or introducing a wrapper instance with a second source of decomposition data.
- The sibling carrier API is retained only for source compatibility.  Its current
  `natToIntGradingDecomposition` is a legacy bridge built from `IsInternal.chooseDecomposition`; a
  future migration should give that carrier owner an explicit `decompose` map and two inverse-law
  theorems, then identify it with this family-level transport where the carriers coincide.
- The projective-space grading is a transparent specialization of this bottom extension. Its
  geometric namespace retains short source-facing branch and multiplication lemmas, while Hilbert
  and projective consumers share the same carrier and graded-action infrastructure.
- The current compatibility names repeat `natToInt` in every declaration, and
  `natToIntGradingDecomposition`/`natToIntDecompose_component_coe` are too long for routine use.
  After the concurrently edited Chap10 callers migrate, the canonical namespace should be
  `DirectSum.Decomposition.NatToInt` with short owners `grading`, `equiv`, `componentMap`, `lift`,
  `decompose`, and `gradedSMul`.  The migration should update callers in place; it should not leave a
  permanent second layer of alias declarations whose only purpose is the old prefix.
- The decomposition instance is attached to the natural grading family, which is the coherent
  canonical extension; callers do not pass a duplicate local instance.  It has priority `100` so
  a source-specific decomposition can win typeclass search without losing the automatic canonical
  transport; the parameterized `#synth` at the end of the leaf guards that inference contract.
  Its `decompose'` field is the explicit composition `natToIntLift ∘
  decomposeLinearEquiv`; only inverse laws remain proof debt.
- The family and its decomposition instance are marked reducible because this is a canonical
  reindexing, not a competing representation; controlled unfolding lets `DirectSum.decompose`
  bridges reduce to the named map without asking callers to install proof-local pins.
- The current component equivalence is intentionally indexed by `(n : ℤ)` for a natural `n`, which
  is the source-facing normal form and is definitionally witness-free.  A future companion
  `equiv_of_nonneg` for an arbitrary `d : ℤ` with `0 ≤ d` should be added only once the proof-stage
  API can provide its equality transport without hiding a concrete equivalence behind `sorry`.
  Until then, `natToIntGrading_eq_nat` is the explicit rewrite boundary for arbitrary nonnegative
  degrees.
- `natToIntGradingEquiv`, `natToIntComponentMap`, and `natToIntLift` do not require
  `[DirectSum.Decomposition 𝒩]`; the instance first becomes mathematically relevant when the
  ambient element is decomposed by `natToIntDecompose`.
- `natToIntGrading_gradedSMul` is both an explicitly callable theorem and a priority-`100` instance.
  Its premise is the original natural graded action, so search strictly reduces to an existing
  owner and does not invent scalar data.  The low priority avoids competing with a deliberately
  source-specific integer action; the terminal `#synth` records the intended automatic route.
- `natToIntGradingEquiv` uses the definitional natural-degree reduction directly, so the concrete
  equivalence and every map built from it are free of `sorryAx`. `#print axioms` leaves `sorryAx`
  only on theorem laws and the decomposition instance assembled from its two inverse-law proofs.
- The subtype-level coordinate lemmas are stated with Mathlib's bundled `DirectSum.component`
  linear map, matching downstream compositions and avoiding forced unfolding to raw `DFinsupp`
  application.
- Public direct-sum family expressions use the bundled submodule families directly (for example,
  `fun d ↦ natToIntGrading 𝒩 d` and `fun n ↦ 𝒩 n`) rather than spelling the coercion as `↥(...)`.
  This keeps statements short and lets the expected `DirectSum` type insert the canonical
  `Submodule` carrier coercion, while preserving exactly the same component types after
  elaboration.
- `natToIntDecompose_nat_apply` is included in the declaration audit alongside the component
  companions; its ambient-value proof is a separate proof unit, not silently absorbed into the
  component-level rows.
- The general component formula is intentionally not a simp lemma: simplifying an arbitrary
  component through the source decomposition is too aggressive and can block off-diagonal rules.
  Only the homogeneous matching, different-degree, and negative-degree specializations are tagged
  `[simp]`.
- `Mathlib.Algebra.GradedMulAction` is a narrow direct import required by the final theorem's
  ambient class, keeping the module graph honest and avoiding a hidden transitive dependency.
- `Mathlib.Tactic.CrossRefAttribute` is a plain implementation import for tags, so the public
  reindexing API does not export command-only infrastructure.

## Deferred proof units

| Proof unit | Obligation kind |
| --- | --- |
| `natToIntGrading_eq_nat` | Nonnegative branch of the explicit bottom extension. |
| `natToIntGrading_eq_bot` | Negative branch of the explicit bottom extension. |
| `natToIntGrading_nat_eq` | Cast the natural index into the integer presentation. |
| `natToIntGradingEquiv_coe` | Ambient coercion law for the explicit component equivalence. |
| `natToIntLift_lof` | `DirectSum.toModule_lof` computation for the named lift. |
| `natToIntDecompose_left_inv` | Recomposition of the explicit integer decomposition recovers the module element. |
| `natToIntDecompose_right_inv` | Decomposition after recomposition is the identity on the integer direct sum. |
| `natToIntDecompose_nat_apply` | Ambient value of the nonnegative integer coordinate agrees with the natural coordinate. |
| `natToIntDecompose_component` | General bundled-component formula at a nonnegative index. |
| `natToIntDecompose_component_coe` | Matching coordinate of a natural homogeneous subtype element. |
| `natToIntDecompose_component_ne` | Off-diagonal natural coordinate vanishes. |
| `natToIntDecompose_neg_apply` | Ambient value of every negative coordinate vanishes. |
| `natToIntDecompose_component_neg` | Bundled negative coordinate is zero in the bottom component. |
| `decompose_natToInt` | Bridge from Mathlib's canonical `DirectSum.decompose` spelling to the named map. |
| `natToIntGrading_gradedSMul` | Transport the graded scalar action across the bottom extension. |

The carrier family, decomposition map, and component equivalence remain explicit data; only their
laws and the typeclass-valued transport are deferred proof obligations.
