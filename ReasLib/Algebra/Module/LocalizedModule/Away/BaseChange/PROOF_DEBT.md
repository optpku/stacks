# API rationale: base change for principal module localizations

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `Localization.Away.map_comp_algebraMap` | 5/5 | The equality of the two ring maps is the exact coherence needed by any categorical base-change square.  It is an explicit proposition rather than an instance because many ring maps may connect the same pair of rings. |
| `Localization.Away.baseChangeRestrictScalarsIso` | 5/5 | A target-local module has two canonical `R`-module views, through `R → S → S_(φ a)` and through `R → Rₐ → S_(φ a)`.  Naming their isomorphism once keeps the ring-map equality and both restriction-composition transports out of formal-gluing comparison maps. |
| `ModuleCat.ExtendScalars.awayIso` | 5/5 | This is the canonical bundled form of `Rₐ ⊗[R] M ≃ Mₐ`.  It composes the existing tensor model of `ModuleCat.extendScalars` with `LocalizedModule.equivTensorProduct`, so it does not introduce another tensor or localization datum. |
| `LocalizedModule.Away.baseChangeIso` | 5/5 | The target is deliberately the scalar extension along `Localization.awayMap φ a`, not merely the same carrier with its scalars restricted to `Rₐ`.  This makes the comparison genuinely `S_(φ a)`-linear and therefore suitable for transporting overlap isomorphisms in principal-open gluing. |
| `LocalizedModule.Away.productBaseChangeIso` | 5/5 | Pairwise gluing overlaps use the literal denominator `φ a * φ b`.  This comparison consumes `Localization.Away.productMap` and therefore avoids transporting every overlap module through the propositional equality `φ (a * b) = φ a * φ b`. |
| `moduleCatExtendScalarsTensorIso` | 4/5 | `Remark_15_90_10` retains its historical root name as an `abbrev` of `ModuleCat.ExtendScalars.tensorIso`, so existing chapter proofs keep their exact surface without creating a second tensor-model datum. |
| `awayExtendScalarsIso` | 4/5 | The chapter name is an `abbrev` of `ModuleCat.ExtendScalars.awayIso`; later chapter files can migrate independently while all constructions already share the canonical owner. |

The primary input is a ring homomorphism `φ : R →+* S`.  No ambient
`Algebra R S` instance is installed: the actual map is mathematically
primary, and avoiding an arbitrary algebra instance prevents instance
diamonds.  Flatness, finite generation, a covering condition, and
nontriviality play no role in the comparison and are intentionally absent.

The element `a`, the module `M`, and the ring map `φ` remain explicit because
none is canonically recoverable.  The localization rings and their maps are
derived canonical objects and therefore are not additional parameters.

The current `baseChangeIso` places `R` and `S` in one universe because it uses
`ModuleCat.extendScalarsCommSq`, whose lower-level
`ModuleCat.extendScalarsComp` dependency currently has that restriction.
This is an implementation boundary, not a mathematical hypothesis; a future
generalization should start at that lower-level owner.  Its module parameter
is correspondingly written in `ModuleCat.{max u v} R`, because Mathlib's
current `ModuleCat.extendScalarsComp` comparison acts on that normalized
universe.  Downstream gluing data must lift their overlap isomorphisms
explicitly rather than treating this universe normalization as definitional.

The data path of `baseChangeIso` is explicit:

1. use `ModuleCat.ExtendScalars.awayIso` on the target-side localization;
2. cross the canonical scalar-extension square;
3. apply scalar extension to the source-side `awayIso`.

Consequently, no tensor comparison, module carrier, or chosen inverse is
hidden behind `sorry`.  `awayIso` may inherit `sorryAx` from Prop-valued law
fields of the existing tensor-model owner, and `baseChangeIso` additionally
inherits the propositional commutativity proof below; these are proof debt,
not missing non-Prop data.

`productBaseChangeIso` follows the identical three-step data path, replacing
the ordinary `awayMap` by `Localization.Away.productMap`.  This separate API
is justified by the public target type: pairwise overlap families are indexed
by `φ a * φ b`, while `baseChangeIso φ (a * b)` is indexed by `φ (a * b)`.
Those rings are canonically equivalent but not definitionally equal, and
putting that cast inside every overlap isomorphism would make the gluing API
fragile.

This leaf is the immediate low-level dependency for a future
`LocalizedModule.Away.Gluing.baseChange`: each local piece uses
`ModuleCat.extendScalars (Localization.awayMap φ (f i))`, and each overlap is
transported through `baseChangeIso φ (f i * f j)`.

## Proof-unit manifest

- `Localization.Away.map_comp_algebraMap` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/BaseChange.lean` is `:= sorry`.

The four isomorphism declarations are explicit data definitions rather than
proof units.

The compatibility declarations `moduleCatExtendScalarsTensorIso` and
`awayExtendScalarsIso` in
`stacks_project/Chap15/Remark_15_90_10.lean` are explicit abbreviations, not
proof units.  The older `awayBaseChangeComparisonIso` remains a distinct
source-facing `Rₐ`-linear view; it is not treated as an alias of the stronger
`S_(φ a)`-linear `LocalizedModule.Away.baseChangeIso`.
