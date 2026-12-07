# Graded scalar-decomposition API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `DirectSum.coe_decompose_smul_of_left_mem` | `promote` | This is the source-independent coordinate theorem for a homogeneous scalar acting on an arbitrary module element.  It only needs the module-side decomposition, so polynomial and scalar-side decomposition data are not forced on callers. |
| `DirectSum.coe_decompose_smul_of_right_mem` | `promote` | This is the symmetric theorem for an arbitrary scalar acting on a homogeneous module element.  The scalar decomposition is genuinely needed to name the matching scalar component. |
| `DirectSum.coe_decompose_smul_vadd_of_left_mem` | `promote` | The common cancellation surface removes a repeated unique-fibre proof and writes the target degree as `i +ᵥ j`, matching human graded-module notation. |
| `DirectSum.coe_decompose_smul_vadd_of_right_mem` | `promote` | The right-hand cancellation surface is the symmetric specialization used by polynomial-generator calculations. |
| `DirectSum.decompose_of_mem_same` / `decompose_of_mem_ne` | `reuse_existing` | Mathlib already owns the one-degree projection and off-degree vanishing lemmas; the new layer only combines them with finite direct-sum expansion. |
| `SetLike.GradedSMul` | `reuse_existing` | The action-compatibility class is the canonical owner of the degree rule `i +ᵥ j`; no chapter-specific homogeneous-action predicate is introduced. |
| `IsLeftCancelVAdd` / `IsCancelVAdd` | `reuse_existing` | Cancellation is an optional index property, not part of the core graded action.  The core theorem therefore accepts a unique fibre at one target degree and the corollary asks for the standard global class. |

## API design reasons

- The two core names deliberately mirror Mathlib's `DirectSum.coe_decompose_mul_add_of_left_mem` and
  `...right_mem`.  `left_mem` means the scalar is homogeneous, while `right_mem` means the module
  vector is homogeneous; the orientation is thus visible without a chapter-specific name.
- The core hypothesis is
  `∀ j', i +ᵥ j' = n ↔ j' = j` (or its scalar-index analogue), rather than a global
  `Function.Injective` or a cancellative typeclass.  This is the exact finite-fibre condition used
  by the projection proof and supports actions whose translation is injective only on a relevant
  fibre.  It also keeps unusual gradings from being forced into an additive-cancellation model.
- The left theorem does not require `DirectSum.Decomposition 𝒜`, `DecidableEq ιA`, or scalar
  additivity: a homogeneous scalar is supplied by membership, and `[DistribSMul A M]` is exactly the
  law needed to expand the module element.  These omitted parameters are intentional API
  minimization, not hidden local instances.
- The right theorem requires `DirectSum.Decomposition 𝒜` because an arbitrary scalar must first be
  expanded into homogeneous scalar components.  It uses the standard `[Semiring A] [Module A M]`
  layer, which supplies the additive scalar law needed to distribute that expansion; no ad-hoc
  `let` or local additive-action structure is exposed.
- The statements return ambient values with a smallest type ascription, not public subtype `.1`
  projections or explicit `↥` carriers.  This leaves the decomposition owner replaceable while
  preserving the mathematical equation used by downstream rewrites.
- The file is independent of `GradedModule.MapsTo`: the same/off-degree cases are stated directly
  here because the weakest scalar-action consumers need only `[DistribSMul A M]` and often do not
  have the scalar-tower assumptions required by `MapsTo.smul`.  Consumers that already have such a
  tower may still use `MapsTo.smul` plus its projection lemmas; the two owners therefore serve
  distinct assumption layers rather than duplicating a theorem.
- Mathlib's `GradedModule.linearEquiv` was evaluated as an alternative owner.  It is appropriate
  when a full graded-ring/module structure is already present, but its stronger index and action
  assumptions are unnecessary for the unique-fibre coordinate calculation.  This leaf is the
  weaker coordinate layer, not a replacement for that equivalence.
- The declarations live in `namespace DirectSum`, so statements use `decompose` directly.  This
  keeps the public equations at the same short level as Mathlib's neighboring multiplication API.
- No polynomial, integer, order, finite-generation, or quotient hypothesis is present.  Those are
  specializations/facades and should import this leaf directly when they need the coordinate API.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `coe_decompose_smul_of_left_mem` | Expand the module element into homogeneous components and retain the unique target fibre using `SetLike.GradedSMul.smul_mem`. |
| `coe_decompose_smul_vadd_of_left_mem` | Apply the core theorem with the `IsLeftCancelVAdd` fibre equivalence. |
| `coe_decompose_smul_of_right_mem` | Expand the scalar into homogeneous components, use the graded action, and retain the unique scalar fibre. |
| `coe_decompose_smul_vadd_of_right_mem` | Apply the core theorem with the `IsCancelVAdd` fibre equivalence. |

All deferred units are propositions; no carrier, map, or chosen decomposition data is hidden behind
`sorry`.

## Adoption status

The direct Chap10 scalar-projection helpers currently duplicate these formulas in
`stacks_project/Chap10/Lemma_10_58_10/ScalarHilbertSerre.lean` and its induction companion.  That
source is concurrently maintained, so this leaf records the owner and the exact replacement
mapping without editing the live proof.  The intended next consumer change is:

| Chapter helper | ReasLib owner |
| --- | --- |
| `scalar_decompose_degree_succ_smul_eq` | `coe_decompose_smul_vadd_of_left_mem` |
| `scalar_decompose_smul_homogeneous_generator_eq` | `coe_decompose_smul_of_right_mem` |
| same/off-degree homogeneous scalar projections | `GradedModule.MapsTo.smul` + `decompose_apply_of_mem/_of_ne` |
