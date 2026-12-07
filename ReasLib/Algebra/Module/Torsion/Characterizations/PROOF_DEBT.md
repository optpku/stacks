# Torsion characterizations: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Submodule.mem_torsion_iff_exists_ne_zero_smul_eq_zero` | 5/5 | This is the domain-facing elementwise view of Mathlib's `Submodule.torsion`.  The scalar and its nonzero proof remain existential data because no annihilator is canonical. | `:= sorry` |
| `Submodule.isTorsionFree_iff_forall_mem_torsion_eq_zero` | 5/5 | The theorem connects the canonical typeclass predicate to the source's elementwise formulation without defining a second torsion-free predicate. | `:= sorry` |
| `Module.isTorsion_iff_forall_mem_torsion` | 5/5 | The torsion-module view needs no domain hypothesis: membership in the canonical torsion submodule already records annihilation by a non-zero-divisor. | `:= sorry` |

The owner leaves `Submodule.torsion`, `Module.IsTorsionFree`, and `Module.IsTorsion` as the
primitive Mathlib APIs.  Elementwise witnesses and implications are explicit propositions, not
instances.  The first theorem uses `[IsDomain R]` exactly to identify non-zero-divisors with
nonzero scalars; the third deliberately stays at the commutative-semiring/additive-monoid level.
No notation, choice-valued annihilator, or replacement structure is introduced.

## Exact proof-unit manifest

All three declarations are in `ReasLib/Algebra/Module/Torsion/Characterizations.lean` and have
bodies exactly `:= sorry`.

1. Rewrite `Submodule.mem_torsion_iff` and use `mem_nonZeroDivisors_iff_ne_zero`.
2. Combine `Submodule.isTorsionFree_iff_torsion_eq_bot` with `Submodule.eq_bot_iff`.
3. Unfold `Module.IsTorsion` and rewrite pointwise with `Submodule.mem_torsion_iff`.

All three declarations are propositions and introduce no concrete data owner.
