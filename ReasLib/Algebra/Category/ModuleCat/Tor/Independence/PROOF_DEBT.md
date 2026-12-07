# Proof Debt: Tor independence

Tor independence is proposition-valued throughout this owner tree. No resolution, localization,
or Tor object is selected by a deferred theorem.

## API design reasons

| Owner API | Design reason |
|---|---|
| `ModuleCat.Tor.obj` | Gives the degree-indexed bundled Tor object once, using the canonical Mathlib bifunctor. It is an abbreviation rather than a competing Tor construction. |
| `ModuleCat.Tor.IsIndependent` | Defines independence for arbitrary bundled modules, so algebra-facing callers specialize with `ModuleCat.of` and do not duplicate the predicate for each carrier presentation. |
| `IsIndependent.isZero` | Is the direct elimination rule at one positive degree, avoiding repeated unfolding at call sites. |
| `IsIndependent.iff_succ` | Provides the successor-indexed form used by induction and derived truncation arguments. |
| `baseChange_extendScalars` | Owns the generic bundled-module theorem. The map `f` and its flatness proof stay explicit because flatness is map-specific evidence, not ambient canonical structure. |
| `baseChange_tensorProduct` | Supplies the algebra-facing `A tensor_R S` presentation used by the source. The local right-algebra instance fixes tensor orientation only inside this specialization. |
| `tfae_localization` | Packages the global, compatible-prime-local, and tensor-product-prime-local criteria in one `List.TFAE`, preserving their exact logical equivalence. |

The two `letI` declarations inside the compatible-prime clause of `tfae_localization` resolve an
instance diamond: each localization algebra structure must be oriented from the common base prime
to the chosen prime above it. They are dependent statement-local pins and are not exported. The
current same-universe ModuleCat boundary matches Mathlib's Tor monoidal instance; a larger module
universe should use a separate universe-transport bridge.

## Proof-unit manifest

The following declarations have body exactly `:= sorry`:

- `ModuleCat.Tor.IsIndependent.isZero` and `ModuleCat.Tor.IsIndependent.iff_succ` in
  `ReasLib/Algebra/Category/ModuleCat/Tor/Independence.lean`;
- `ModuleCat.Tor.IsIndependent.baseChange_extendScalars` and
  `ModuleCat.Tor.IsIndependent.baseChange_tensorProduct` in
  `ReasLib/Algebra/Category/ModuleCat/Tor/Independence/BaseChange.lean`;
- `ModuleCat.Tor.IsIndependent.tfae_localization` in
  `ReasLib/Algebra/Category/ModuleCat/Tor/Independence/Localization.lean`.

`obj` is explicit abbreviation data and `IsIndependent` is a transparent proposition definition.
