# Restricted-scalar quotient finiteness memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.eq_range` | promote | The component is canonically the image of the restricted quotient map, independently of any polynomial presentation. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.comap_map_eq_kernel_map` | promote | The two subtype presentations of the intersection are needed by rank-nullity and recur for arbitrary graded submodules. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.moduleFinite` | promote | Finiteness of a quotient component is a range-of-a-finite-source fact, not a Hilbert-function fact. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.comap_moduleFinite` | promote | This is a convenient bridge from explicit per-component `hfinite` evidence.  Its ring-level `[IsNoetherianRing R]` hypothesis is essential: a submodule of a finite module need not be finite over a non-Noetherian ring. |
| `Submodule.Intersection.swapEquiv` / `moduleFinite` | reuse_existing | The canonical fine-grained owners now live below the graded layer. They accept `[IsNoetherian R (𝒜 i)]`, transport across the two intersection subtype owners, and expose the local Noetherian specialization. |
| `Submodule.Intersection.moduleFinite_of_isNoetherianRing` | reuse_existing | The explicit-evidence companion consumes the existing `hfinite` term under `[IsNoetherianRing R]`, so the graded bridge can avoid a caller-side `letI`. |
| `Submodule.Quotient.infEquivKer` / `comapEquivKer` / `map_ker_eq_inf` | reuse_existing | The generic quotient leaf makes the ambient `p ⊓ P.restrictScalars R` equivalence canonical, then supplies the existing comap presentation and ambient-image equality as companion bridges. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.finrank_add` | promote | Nat-valued rank-nullity is the canonical reusable statement; the integer coercion is only a companion bridge. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars.finrank_add_int` | promote | This is deliberately a coercion bridge for integer-valued Hilbert/numerical-polynomial APIs; it must not replace the Nat-valued `finrank_add` owner. |
| `Mathlib.Algebra.Module.Submodule.Range` / `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas` imports | reuse_existing | Range finite generation and division-ring rank-nullity are Mathlib-owned infrastructure; this leaf only supplies the restricted-scalar component identifications. |

## Proof debt

The current source defers only the following six Prop-valued obligations.  The data owners are
explicit (`range`, `ker`, `finrank`, and the supplied finite term); no carrier or witness is hidden
behind `sorry`.

| Proof unit | Obligation and design reason |
| --- | --- |
| `quotientGradingRestrictScalars.eq_range` | Identify the source component image with the range of the restricted quotient map; this is the canonical boundary consumed by Mathlib range APIs. |
| `quotientGradingRestrictScalars.comap_map_eq_kernel_map` | Compare the two native subtype presentations after mapping to the ambient module; retained for existing rank-nullity callers while new code can use `Submodule.Quotient.infEquivKer`. |
| `quotientGradingRestrictScalars.moduleFinite` | Transport finite generation from a finite source component through the restricted quotient range; no Hilbert-function assumption is needed. |
| `quotientGradingRestrictScalars.comap_moduleFinite` | Use Noetherianity plus explicit component finiteness to control the intersection submodule; the Noetherian hypothesis is essential over a general ring. |
| `quotientGradingRestrictScalars.finrank_add` | Apply the canonical finite-dimensional rank-nullity identity in `ℕ`; this is the root rank API for downstream arithmetic. |
| `quotientGradingRestrictScalars.finrank_add_int` | Coerce the Nat-valued identity to `ℤ` for numerical-polynomial/Hilbert consumers; it is a bridge and must not become the linear-algebra owner. |

No chapter-specific carrier, scalar ring, or Hilbert-polynomial definition is introduced here.

## API design reasons

- The namespace `DirectSum.Decomposition.quotientGradingRestrictScalars` follows the family owner and
  keeps the short theorem names `eq_range`, `moduleFinite`, and `finrank_add` searchable.  The
  namespace is preferable to repeating the long carrier name in every declaration.
- The family index is mathematically arbitrary.  The current source still carries a section-level
  `[DecidableEq ι]` inherited from neighboring decomposition code, but these six pointwise
  statements do not use it; the concurrent source should remove that parameter at this leaf.
- `hfinite` remains explicit in the existing convenience bridge because downstream data often
  arrives as `∀ i, Module.Finite R (𝒜 i)`.  Callers that already have
  `[IsNoetherian R (𝒜 i)]` should use `Submodule.Intersection.moduleFinite`
  directly.  Under `[IsNoetherianRing R]`, the explicit-evidence companion
  `Submodule.Intersection.moduleFinite_of_isNoetherianRing` consumes the term without a caller-side
  `letI`.
- `comap_map_eq_kernel_map` remains an ambient-image equality for existing rank-nullity callers.
  New code should use `infEquivKer` as the canonical data owner or `map_ker_eq_inf` when an ambient
  submodule equality is enough.  `comapEquivKer` is the thin source-facing bridge from the
  `P`-owned intersection subtype to the `𝒜 i`-owned kernel subtype.
- `finrank_add` is the primary theorem over a `DivisionRing`; the integer-valued theorem is kept
  separate so coercion-heavy numerical-polynomial consumers do not force `ℤ` into the linear algebra
  root API.
- Consumers should import `ReasLib.LinearAlgebra.Quotient.Intersection` for the kernel equivalence
  and add `ReasLib.Algebra.Module.Submodule.Finite.Noetherian` only when they need the Noetherian
  finite bridge.  The graded `Finite.Intersection` path is a tagged discoverability facade, not the
  mathematical owner; keeping these leaves separate prevents all quotient-finrank users from
  acquiring Noetherian infrastructure.

## Concurrent source handoff

- The current `Quotient.lean` caller of `Submodule.liftQ` needs explicit codomain parameters in the
  elaborator-sensitive form
  `(R₂ := R) (M₂ := DirectSum ι (fun i ↦ ↥(...))) (τ₁₂ := RingHom.id R)`.  This is a type-directed
  elaboration pin, not a new mathematical assumption; an isolated overlay compiled after adding
  exactly these arguments.  The shared source was left untouched while another session owns it.
- The neighboring `Graded/Submodule.lean` still spells the direct-sum family as
  `DirectSum ι (submoduleGrading 𝒜 P)` even though `submoduleGrading 𝒜 P i` is a submodule and the
  summand type must be its carrier `↥(submoduleGrading 𝒜 P i)`.  The eventual fix should make that
  carrier explicit in the family type and then replace `IsInternal.chooseDecomposition` with the
  named witness/decompose/inverse-law construction; no quotient-finiteness theorem should paper over
  this type mismatch.
- The pointwise statements in the current aggregate source do not use `[DecidableEq ι]`; the next
  owner should remove that ambient parameter rather than forcing every graded consumer to provide
  an index decision procedure.
- The restricted-scalar action section currently presents both `[SMul R S]` and `[Module R S]`.
  Once the concurrent owner repairs that section, the module action should be inferred from the
  `Module R S` instance to avoid an overlapping-instance diamond.
