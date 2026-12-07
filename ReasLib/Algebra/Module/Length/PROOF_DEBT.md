# Module-length proof debt

All theorem obligations below are statement-stage placeholders.  The base length
and finiteness APIs reuse Mathlib's canonical predicates and invariants; the
`Semilocal` leaf uses Mathlib's `Ideal.inertiaDeg` coefficients.  This directory
introduces no new residue-field algebra instance or non-Prop witness owner.

Reuse assessment: `reuse_existing` for `Module.length`, `IsFiniteLength`, and
Mathlib's Noetherian/Artinian finiteness criterion; `thin_bridge` for the
source-facing finite-generation consequences added for Chapter 10.

| Owner | Obligations |
| --- | --- |
| `Semilocal` | `length_eq_finsum_inertiaDeg_mul_localized`, `length_eq_sum_inertiaDeg_mul_localized`, `isFiniteLength_restrictScalars_of_residueFinite` |
| `02LZ` | `Module.Finite.of_isFiniteLength`, `Module.finite_of_length_ne_top`, `Module.finite_of_length_lt_top` |
| `ResidueField` | `Module.isTorsionBySet_iff_smul_top_eq_bot`, `Module.length_eq_rank_quotient_of_isTorsionBySet`, `Module.isFiniteLength_iff_finite_of_isTorsionBySet` |

## API design reasons

- `Module.Finite.of_isFiniteLength` is the predicate-level bridge: `IsFiniteLength` is not a
  typeclass, so callers can turn its canonical Noetherian half into `Module.Finite` without a
  repeated local instance construction.  It remains a theorem, rather than a global instance,
  to avoid changing typeclass search for arbitrary modules.
- `Module.finite_of_length_ne_top` uses the canonical `Module.length_ne_top_iff` interface.  The
  `≠ ⊤` formulation is the stable owner-facing criterion because it avoids an order coercion and
  is exactly the proposition exposed by Mathlib.
- `Module.finite_of_length_lt_top` is a thin source bridge for the `< ⊤` wording in Lemma 10.52.2.
  It intentionally delegates to the preceding criterion instead of becoming a second finiteness
  owner.
- The declarations live under `Module` and `Module.Finite`, where the carrier and the conclusion
  are already named.  This keeps names short and avoids a chapter-root alias; downstream code can
  import this leaf directly and reuse the same instance parameters as the Mathlib statements.
- `Module.isTorsionBySet_iff_smul_top_eq_bot` puts the canonical predicate first and does not
  require maximality: annihilation is meaningful for every ideal.  The Chapter 10 equality-first
  theorem remains a source-facing reverse bridge.
- `Module.length_eq_rank_quotient_of_isTorsionBySet` keeps the quotient module structure inside a
  `letI` because it is deterministically supplied by `hM`; callers should not rebuild or expose a
  second residue-field action.
- `Module.isFiniteLength_iff_finite_of_isTorsionBySet` requires `m.IsMaximal`, exactly where the
  quotient must be a field.  Neither side is installed as an ambient instance, so the iff remains
  usable in both directions without changing typeclass search.

## Residue-field statement-stage proof units

| Declaration | File | Body |
|---|---|---|
| `Module.isTorsionBySet_iff_smul_top_eq_bot` | `ReasLib/Algebra/Module/Length/ResidueField.lean` | `:= sorry` |
| `Module.length_eq_rank_quotient_of_isTorsionBySet` | `ReasLib/Algebra/Module/Length/ResidueField.lean` | `:= sorry` |
| `Module.isFiniteLength_iff_finite_of_isTorsionBySet` | `ReasLib/Algebra/Module/Length/ResidueField.lean` | `:= sorry` |
