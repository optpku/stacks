# Sequential finite-projective limits: API design and proof debt

## `FiniteProjectiveLimit.lean`

This leaf specializes the existing varying-ring sequential module system and derived-limit owner
to the finite-projective criterion of tag `0D4B`.

## API design reasons

| Declaration | Reuse | Design reason |
| --- | ---: | --- |
| `stage` | 5/5 | A transparent view through the canonical evaluation functor keeps every stage definitionally equal to the module-system owner; no second family of modules is stored. |
| `inverseLimit` | 5/5 | A transparent view through `DerivedLimit.ringedModuleInverseLimitFunctor` fixes the correct module over `lim Aₙ` without rebuilding an entrywise limit. |
| `stageTransition` | 5/5 | This exposes the module system's successor morphism after the canonical restriction of scalars, which is the datum whose adjoint is the source base-change map. |
| `stageBaseChangeComparison` | 5/5 | The comparison `Aₙ ⊗[Aₙ₊₁] Mₙ₊₁ ⟶ Mₙ` is defined as the adjunction transpose of `stageTransition`; this makes the natural map explicit instead of stating only that some isomorphism exists. |
| `stageProjection` | 5/5 | This is the canonical limit cone projection, with scalars restricted along `lim Aₙ → Aₙ`; keeping it as an abbrev preserves the cone equation definitionally. |
| `inverseLimitBaseChangeComparison` | 5/5 | The comparison `Aₙ ⊗[lim Aₙ] lim Mₙ ⟶ Mₙ` is the adjunction transpose of the canonical limit projection, so the source's recovered-stage map is named before its bijectivity is asserted. |
| `inverseLimit_finite` | 5/5 | Finiteness is an independently reusable conclusion and is kept atomic rather than bundled with projectivity and all stage comparisons. |
| `inverseLimit_projective` | 5/5 | Projectivity is split from finiteness because downstream typeclass installation often needs one property at a time. |
| `inverseLimitBaseChangeComparison_bijective` | 5/5 | This states bijectivity of the named canonical map, not merely existence of an equivalence, preserving the computational comparison required by later base-change arguments. |

Stage finiteness, positive-stage flatness, and initial projectivity are bracketed because they are
canonical module properties used repeatedly by typeclass search. The hypotheses `h_surjective`,
`h_locallyNilpotent`, and `h_baseChange` remain explicit propositions: they concern the selected
transition system and must not create global instances. The inequality
`RingHom.ker (ρ n) ≤ nilradical (A (n + 1))` is retained because it is the exact source-level form
of local nilpotence used by the sequential ring system; requiring a separate wrapper would add no
information. No local notation or local instance is needed in the public owner.

The concrete successor and inverse-limit comparison morphisms are explicit.  The inherited
`sorryAx` in `inverseLimitBaseChangeComparison` comes from the Prop-valued compatibility law for
the existing inverse-limit ring projections. Its underlying cone projection and adjunction
transpose are explicit; no carrier or morphism is selected by `sorry`. The
`stageBaseChangeComparison` axiom audit has no `sorryAx`.

## Exact proof-unit manifest

All deferred declarations are in
`ReasLib/Algebra/Category/ModuleCat/Sequential/FiniteProjectiveLimit.lean` and have bodies exactly
`:= sorry`.

1. `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimit_finite`
   -- prove finiteness from surjective transitions, locally nilpotent kernels, stagewise
   finiteness/flatness, initial projectivity, and the successor comparisons.
2. `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimit_projective`
   -- lift the finite-projective stage-zero module over the henselian inverse-limit pair and
   identify it with the module inverse limit.
3. `CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit.inverseLimitBaseChangeComparison_bijective`
   -- identify each canonical adjunction transpose with the recovered stage module.
