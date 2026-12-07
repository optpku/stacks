# Proof Debt: principal-open Cech torsion criteria

This leaf extracts the reusable algebra behind Stacks tag `0565` from
`stacks_project/Chap10/Lemma_10_24_4.lean`.  It depends only on the canonical
principal-open Cech family map and Mathlib's module-torsion API; it has no
chapter import and is intentionally not added to a concurrently edited
aggregate.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.smulFamilyMap` | 5/5 | This is the concrete coordinatewise datum `m ↦ (f i • m)ᵢ`. Naming it removes repeated raw `LinearMap.pi` expressions and gives downstream proofs a stable object. It is defined already over `CommSemiring` and `AddCommMonoid`, the assumptions required by its data. |
| `LocalizedModule.Away.Cech.smulFamilyMap_apply` | 5/5 | The pointwise computation theorem is the public specification of the data owner, so consumers need not unfold `LinearMap.pi` or `DistribSMul.toLinearMap`. |
| `LocalizedModule.Away.Cech.ker_smulFamilyMap` | 5/5 | Kernel equality is the exact representation-independent meaning of the scalar family map. It remains at the semiring/monoid level because neither subtraction nor localization is involved. |
| `LocalizedModule.Away.Cech.familyMap_apply_eq_zero_iff_exists_pow_smul_eq_zero` | 4/5 | This is the elementwise kernel criterion supplied by localization away from each `f i`. Positive exponents are explicit data from the source statement; no finiteness assumption is needed at this stage. `CommRing` is retained because Mathlib's `LocalizedModule.mem_ker_mkLinearMap_iff` currently has that boundary. |
| `LocalizedModule.Away.Cech.familyMap_injective_iff_torsionBySet_eq_bot` | 5/5 | This is the canonical finite-family criterion used by ideal-power torsion arguments. `Finite ι` is mathematically essential for combining the independently chosen exponents; `AddCommGroup`/`CommRing` are required to identify injectivity with a zero kernel. |
| `LocalizedModule.Away.Cech.familyMap_injective_iff_smulFamilyMap_injective` | 5/5 | This is the source-facing `0565` comparison, now expressed entirely through named data owners. It is a corollary of the two torsion descriptions and is retained because two chapter consumers use precisely this conversion. |
| `away_localization_family_map_injective_iff_torsionBySet_eq_bot` | 4/5 | The Chapter 10 spelling remains a deprecated source bridge because a concurrently modified Chapter 15 consumer still imports that chapter. Its old `awayLocalizationFamilyMap` surface is preserved exactly while new code uses the Cech owner. |
| `away_localization_family_map_injective_iff_smul_family_map_injective` | 4/5 | This is the verbatim `0565` theorem name and raw-`LinearMap.pi` statement. Keeping it as a deprecated bridge preserves the textbook entry and existing dirty consumer without making the raw expression the canonical data owner. |

No typeclass input is rebuilt with a local instance, and no notation is
introduced.  `M` and `f` stay explicit because they are the primary module and
finite covering family; the index type and ambient ring remain inferable.

## Concrete-data audit

`smulFamilyMap` is an explicit `LinearMap.pi` construction and contains no
proof placeholder.  Its `#print axioms` output must not contain `sorryAx`.
All other declarations are proposition-valued specifications or comparisons.

## Proof-unit manifest

Every new theorem-like declaration has body exactly `:= sorry`:

| Declaration | File | Body | Reason for deferral |
| --- | --- | --- | --- |
| `LocalizedModule.Away.Cech.smulFamilyMap_apply` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion.lean` | `:= sorry` | pointwise `LinearMap.pi` computation |
| `LocalizedModule.Away.Cech.ker_smulFamilyMap` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion.lean` | `:= sorry` | identify the intersection of scalar kernels with `torsionBySet` |
| `LocalizedModule.Away.Cech.familyMap_apply_eq_zero_iff_exists_pow_smul_eq_zero` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion.lean` | `:= sorry` | unpack the kernel criterion for each away localization |
| `LocalizedModule.Away.Cech.familyMap_injective_iff_torsionBySet_eq_bot` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion.lean` | `:= sorry` | finite-exponent reduction and zero-kernel comparison |
| `LocalizedModule.Away.Cech.familyMap_injective_iff_smulFamilyMap_injective` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion.lean` | `:= sorry` | compare the two injectivity criteria through common torsion vanishing |
| `LocalizedModule.Away.Cech.powerTorsion_eq_bot_of_familyMap_injective` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion/IdealPower.lean` | `:= sorry` | propagate localization-family injectivity from the first ideal-power stage to every positive stage |
| `LocalizedModule.Away.Cech.powerTorsion_eq_bot_tfae` | `ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Torsion/IdealPower.lean` | `:= sorry` | assemble the three source conditions into the canonical finite-family TFAE |
| `away_localization_family_map_injective_iff_torsionBySet_eq_bot` | `stacks_project/Chap10/Lemma_10_24_4.lean` | `:= sorry` | source-name compatibility with the canonical Cech torsion criterion |
| `away_localization_family_map_injective_iff_smul_family_map_injective` | `stacks_project/Chap10/Lemma_10_24_4.lean` | `:= sorry` | source-faithful raw-map view of the canonical named-map comparison |

The source compatibility theorems
`away_localization_family_map_injective_iff_torsionBySet_eq_bot` and
`away_localization_family_map_injective_iff_smul_family_map_injective` remain
in `stacks_project/Chap10/Lemma_10_24_4.lean` with their original statement
shapes and `:= sorry` bodies.  Dirty consumers can therefore migrate later
without a breaking rename.
