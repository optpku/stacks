# Proof Debt: Projective-Factor Ideals

`LinearMap.Factorisation.Projective` carries its midpoint, instances, and maps explicitly.
`Module.projectiveFactorIdeal` is the pullback of the explicit projective-factor submodule along
`LinearMap.lsmul`; its `sorryAx` dependency comes only from the proposition-valued submodule law
proofs.  No theorem in this directory chooses a module, extension, or factorisation as public
data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ProjectiveFactorIdeal` | membership, pointwise views, monotonicity, zero/projective/top criteria | Unfold the ideal pullback and projective-factor submodule; use the zero midpoint, the module itself when projective, and the structured midpoint view. |
| `IdealProjective/Annihilator` | `annihilator_le`, `of_le_annihilator` | Scalar endomorphisms from the annihilator are zero and therefore factor through the zero module. |
| `IdealProjective/Ext` | module/category bridge, positive Ext annihilation, `Ext¹` converses, `eq_iInf_annihilator_ext_one`, and `tfae` | Transfer scalar endomorphisms to `ModuleCat`, apply the generic linear-abelian API, and use ideal extensionality plus membership in an indexed infimum for the ideal-valued equality. |
| `IdealProjective/ShortExact` | `projectiveFactorIdeal_le_X₁`, `isIdealProjective_X₁` | Apply the generic short-exact theorem pointwise and package all good scalars as an ideal inclusion. |
| `IdealProjective/Dual` | `projectiveFactorIdeal.le_dual`, `IsIdealProjective.dual` | Upgrade each factorisation from a finite source to a finite-projective midpoint, dualize its two maps, and identify the dual scalar endomorphism. |

## API design

### Root ideal invariant

| API | Design reason |
| --- | --- |
| `Module.projectiveFactorIdeal` | Pulls the projective-factor submodule back along `lsmul`; this ideal records all good scalars and is strictly stronger than a yes/no predicate. |
| `mem_projectiveFactorIdeal` | Pointwise membership formula for scalar factorisation. |
| `Module.IsIdealProjective` | Defines the source predicate as the ideal inclusion `I <= projectiveFactorIdeal R M`; it is deliberately not a typeclass because many ideals may apply. |
| `isIdealProjective_iff` | Source-facing pointwise criterion over elements of `I`. |
| `IsIdealProjective.mem_projectiveFactorIdeal` | Applies the inclusion to one scalar without unfolding it. |
| `IsIdealProjective.factorisation` | Returns structured factorisation existence under `Nonempty`, preserving midpoint data when needed. |
| `IsIdealProjective.factorsThroughProjective` | Compatibility view with explicit existential modules/maps for older consumers. |
| `IsIdealProjective.mono` | Contravariant ideal monotonicity is ordinary inclusion transitivity. |
| `IsIdealProjective.zero` | Every module satisfies the bottom-ideal case. |
| `IsIdealProjective.of_projective` | A projective module uses itself as midpoint for every scalar. |
| `IsIdealProjective.top_iff` | Recovers ordinary projectivity from the top-ideal case. |
| `projectiveFactorIdeal.eq_top_iff` | Strong ideal-valued formulation of the same projectivity criterion. |

### Annihilator, Ext, exactness, and duality

| API | Design reason |
| --- | --- |
| `projectiveFactorIdeal.annihilator_le` | Records the strongest ideal inclusion: zero scalar actions factor through zero. |
| `IsIdealProjective.of_le_annihilator` | Source-facing consequence by inclusion transitivity. |
| `projectiveFactorIdeal.eq_iInf_annihilator_ext_one` | Identifies the complete good-scalar ideal with all degree-one Ext annihilators. |
| `IsIdealProjective.iff_category` | Bridges module scalar factorisations to the generic linear-category owner. |
| `IsIdealProjective.iff_factorsThroughFree` | Atomic free-midpoint view used in the source TFAE. |
| `IsIdealProjective.le_annihilator_ext` | Reusable forward theorem in every positive Ext degree. |
| `IsIdealProjective.iff_ext_one_annihilator` | Atomic degree-one recognition criterion. |
| `IsIdealProjective.iff_ext_one_smul_eq_zero` | Elementwise scalar-action view for computations. |
| `IsIdealProjective.tfae` | Keeps projective/free/Ext formulations synchronized in one source-facing theorem. |
| `ShortExact.projectiveFactorIdeal_le_X₁` | Strong module result comparing the whole quotient and syzygy ideals. |
| `ShortExact.isIdealProjective_X₁` | Source predicate consequence for one ideal. |
| `projectiveFactorIdeal.le_dual` | Strong ideal inclusion under duality of a finite module. |
| `IsIdealProjective.dual` | Source predicate consequence for one ideal. |

Every theorem is proposition-valued.  The only public data owner is
`projectiveFactorIdeal`, whose carrier is explicit and whose inherited `sorryAx` is restricted to
submodule/ideal law proofs.
