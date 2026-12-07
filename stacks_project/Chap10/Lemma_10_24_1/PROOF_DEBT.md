# API Integration Rationale: Lemma 10.24.1

The chapter keeps the two explicit source-facing map names, but the reusable
owners live in `ReasLib.Algebra.Module.LocalizedModule.Away.Cech`.  This keeps
the dependency direction one-way: the library owns the Cech data, while the
chapter records the textbook presentation and compatibility bridges.

| Chapter bridge | Canonical owner | API design reason |
|---|---|---|
| `AwayLocalization.familyMap_eq` | `LocalizedModule.Away.Cech.familyMap` | The owner exposes the family map at the natural module level `M →ₗ[R] ∀ i, LocalizedModule.Away (f i) M`, using the canonical `LocalizedModule.mkLinearMap` for each principal localization.  The chapter's `awayLocalizationFamilyMap` is retained only because the source names this map and existing chapter material may still reference it. |
| `AwayLocalization.compatibilityMap_eq` | `LocalizedModule.Away.Cech.compatibilityMap` | The owner packages the two restrictions to `D(f i * f j)` and their difference in the canonical principal-open Cech namespace.  Reusing `restrictionLeft` and `restrictionRight` avoids another implementation-specific pair of `LocalizedModule.lift` terms and makes the map natural in the module. |

The owner namespace is deliberately below `LocalizedModule.Away.Cech`: it
groups the maps with the exactness API (`familyMap_injective`,
`familyMap_exact`) and avoids long chapter-prefixed declarations.  The owner
uses the weakest stable algebraic assumptions (`[CommSemiring R]` and module
additive structure); the source bridges retain the source's `[CommSemiring R]`
and `[AddCommGroup M]` presentation.  The owner has no local notation or
instance.  The older source proof still has a confined `Away` notation and a
proof-local `IsLocalizedModule` witness for its comparison ladder; each is
annotated in the source with the policy category and a concrete reason, and
none leaks into the shared API.

## Proof-unit manifest

Both bridge proofs are Prop-valued equalities and currently have proof body
exactly `:= sorry` in the statement stage:

| Declaration | File |
|---|---|
| `AwayLocalization.familyMap_eq` | `stacks_project/Chap10/Lemma_10_24_1.lean` |
| `AwayLocalization.compatibilityMap_eq` | `stacks_project/Chap10/Lemma_10_24_1.lean` |

The concrete map data themselves are owned by ReasLib and do not depend on
`sorryAx`; only the two source-to-owner identification propositions are proof
debt.
