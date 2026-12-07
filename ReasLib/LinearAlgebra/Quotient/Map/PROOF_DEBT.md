# Submodule quotient-map API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Submodule.mapQ` / `mapQ_apply` | `reuse_existing` | Mathlib already owns the concrete semilinear map on compatible submodule quotients and its computation rule. |
| `Mathlib.Algebra.Module.LinearMap.End` import | `reuse_existing` | The power-kernel owner uses Mathlib's canonical endomorphism multiplication and power interface; the direct import keeps this dependency visible instead of relying on `Quotient.Basic` transitively. |
| `Submodule.mapQ_surjective_of_surjective` | `promote` | The semilinear form is symmetric with the injectivity criteria and works across a ring homomorphism, while specializing transparently to ordinary linear maps. |
| `Submodule.mapQ_injective_iff` / `mapQ_injective_of_comap_le` | `promote` | The comap criterion is the representation-independent injectivity owner for all quotient maps. |
| `LinearMap.ker_pow_le_comap` | `promote` | Power-kernel invariance supplies the canonical compatibility proof needed by `Submodule.mapQ`; its standalone owner is generalized to semirings. |
| `LinearMap.ker_pow_succ_eq_comap` | `promote` | The equality is the finer filtration API; `ker_pow_le_comap` is retained as the direct compatibility bridge required by `Submodule.mapQ`. |
| `LinearMap.mapQ_ker_pow_injective_iff` | `promote` | The exact next-kernel criterion generalizes the old degree-one scalar theorem to every module endomorphism. |
| `LinearMap.mapQ_ker_pow_injective_iff_eq` | `promote` | The equality companion exposes the standard symmetric meaning of stabilization, while the root iff retains the weaker reverse-inclusion form best suited to direct application. |
| `LinearMap.mapQ_ker_pow_injective_of_iSup_eq` | `promote` | This thin bridge consumes the stable-filtration equality returned in Noetherian applications. |
| Proposed `LinearMap.quotientKerPow` alias | `remove` | `Submodule.mapQ` is already the canonical non-`Prop` data owner; the specialization would add no new operation. |

## API design reasons

- `mapQ_ker_pow_injective_iff` assumes only `[Ring R] [AddCommGroup M] [Module R M]` and an
  explicit endomorphism `f`.  Grading, degree one, scalar multiplication, polynomial rings, and
  Noetherianity are unrelated ways for a caller to produce the fixed-stage kernel condition.
- The `[Ring R]` boundary on the quotient criteria is intentional: Mathlib's canonical
  `Submodule.mapQ` owner itself is defined for rings and additive groups.  The elementary
  kernel-invariance lemma is still kept at its honest `[Semiring R] [AddCommMonoid M]` level,
  because it is useful independently of quotient formation; the difference in assumptions follows
  the underlying operations rather than an artificial uniformity requirement.
- The primary theorem uses the weakest exact condition
  `ker (f ^ (r + 1)) ≤ ker (f ^ r)`.  The `..._iff_eq` companion packages the mathematically
  symmetric successive-kernel equality, so callers with a stabilization theorem do not repeatedly
  combine the reverse condition with the automatic forward inclusion.  Equality with
  `⨆ m, ker (f ^ m)` remains a separate Noetherian-facing bridge rather than being baked into
  either fixed-stage iff.
- `f` and the primary stage `r` are explicit because both choose the quotient map being studied;
  `{r}` is implicit only in the `iSup` bridge, where the equality already determines the stage.
- `ker_pow_le_comap` is separated from the quotient family and uses only `[Semiring R]
  [AddCommMonoid M] [Module R M]`; this preserves the weakest useful filtration API while the
  quotient criteria inherit Mathlib's ring/additive-group boundary.
- `ker_pow_succ_eq_comap` records the exact relationship behind that inclusion, so later proofs can
  rewrite the filtration rather than repeatedly reconstructing the power-composition argument.
  It is intentionally not tagged `[simp]`: automatic expansion of every successive kernel into a
  comap would make filtration goals less readable and can interfere with stabilization rewrites.
- No structure, notation, instance, local declaration, or hidden witness is introduced.  The
  compatibility proof has a short named owner, while consumers continue to see `Submodule.mapQ`
  and can use Mathlib's `mapQ_apply`, `mapQ_comp`, and `mapQ_pow` directly.
- Surjectivity is stated for `M →ₛₗ[σ] M'`, matching the underlying `Submodule.mapQ` data and the
  neighboring injectivity API.  Keeping a same-ring `→ₗ` specialization here would make the two
  directions needlessly asymmetric and force scalar-change callers to rebuild the lemma.
- The `LinearMap` namespace expresses ownership by the endomorphism and keeps the declaration family
  searchable without the false `degree_one` prefix used by the former chapter theorem.
- The Stacks cross-reference attribute is imported only for metadata and is not re-exported;
  quotient-map consumers see the two direct Mathlib data dependencies instead.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `Submodule.mapQ_surjective_of_surjective` | Lift a surjective map to compatible quotients. |
| `Submodule.mapQ_injective_iff` | Identify the kernel of the induced quotient map with the target comap modulo the source. |
| `Submodule.mapQ_injective_of_comap_le` | Apply the comap criterion in the sufficient direction. |
| `LinearMap.ker_pow_le_comap` | Prove invariance of each endomorphism power kernel. |
| `LinearMap.ker_pow_succ_eq_comap` | Identify the next power kernel with the comap of the current one. |
| `LinearMap.mapQ_ker_pow_injective_iff` | Rewrite the comap criterion as stabilization of successive power kernels. |
| `LinearMap.mapQ_ker_pow_injective_iff_eq` | Combine the minimal reverse-inclusion criterion with monotonicity of the power-kernel filtration to expose equality. |
| `LinearMap.mapQ_ker_pow_injective_of_iSup_eq` | Deduce the successive-kernel condition from the supremum equality. |
