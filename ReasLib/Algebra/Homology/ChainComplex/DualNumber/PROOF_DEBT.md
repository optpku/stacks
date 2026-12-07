# Proof Debt: Periodic Dual-Number Complexes

`Periodic.complex` and `Periodic.augmentation` are explicit data. Their only permitted
`sorryAx` dependencies are the proposition-valued differential and chain-map laws supplied by
the named lemmas below.

## API design for the periodic resolution

| API | Reuse | Design reason |
|---|---|---|
| `DualNumber.residueModule` | 5/5 | Uses the canonical quotient by `epsIdeal`; the module carrier is not reconstructed inside the homological owner. |
| `DualNumber.epsEnd` | 5/5 | Centralizes multiplication by epsilon as a `ModuleCat` morphism shared by projective and injective periodic constructions. |
| `DualNumber.residueQuotient` | 5/5 | Centralizes the canonical augmentation target map and its quotient kernel. |
| `DualNumber.Periodic.complex` | 5/5 | Uses `HomologicalComplex.alternatingConst` on `ComplexShape.down Nat`, so parity, shape, and zero-composite data remain with the generic construction.  This chain indexing models a cohomological complex supported in nonpositive degrees. |
| `DualNumber.Periodic.complex_X` | 5/5 | Gives the regular-module formula needed by termwise projectivity and injectivity instances. |
| `DualNumber.Periodic.complex_d` | 5/5 | Gives the multiplication-by-epsilon differential formula without exposing `alternatingConst` internals. |
| `DualNumber.Periodic.augmentationCondition` | 4/5 | Isolates the proposition-valued chain-map law used by the explicit augmentation. |
| `DualNumber.Periodic.augmentation` | 5/5 | Builds the map through the canonical `toSingle0Equiv`; only its chain-map law is proof debt. |
| `DualNumber.Periodic.augmentation_f_zero` | 5/5 | Stabilizes the degree-zero computation as the residue quotient. |
| `DualNumber.Periodic.augmentationQuasiIso` | 5/5 | Registers the resolution property as an instance because quasi-isomorphism is canonical structure attached to this fixed map. |
| `DualNumber.Periodic.termProjective` | 5/5 | Supplies projectivity for every term from the regular-module formula, avoiding downstream `letI` declarations. |
| `DualNumber.Periodic.residueModule_not_projective` | 4/5 | Records the splitting obstruction separately, so the infinite-dimension theorem can be reused without reopening quotient arithmetic. |
| `DualNumber.Periodic.residueModule_projectiveDimension_eq_top` | 5/5 | Exposes the source-facing invariant; periodic self-syzygies turn every finite bound into the preceding contradiction. |
| `DualNumber.regularInjective` | 5/5 | Isolates the field-specific Frobenius/self-injectivity input as a module instance. |
| `DualNumber.regularInjectiveObject` | 5/5 | Transfers self-injectivity to `ModuleCat`, which is the form used by homological complexes. |
| `DualNumber.Periodic.termInjective` | 5/5 | Rewrites every term to the regular module and exposes injectivity without local instance pins. |

`complex` and `augmentation` are the only new homological data owners.  Both are explicit
constructions.  Any reported `sorryAx` is inherited only from square-zero, chain-map, or other
proposition-valued law fields; no term, differential, carrier, or map is theorem-selected.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ChainComplex/DualNumber/Periodic` | `DualNumber.Periodic.complex_X`, `complex_d` | Unfold the generic `HomologicalComplex.alternatingConst` construction for `ComplexShape.down ℕ`. |
| `ChainComplex/DualNumber/Periodic` | `DualNumber.Periodic.augmentationCondition`, `augmentation_f_zero` | Use `DualNumber.epsEnd_comp_residueQuotient` and `ChainComplex.toSingle₀Equiv`. |
| `ChainComplex/DualNumber/Periodic` | `DualNumber.Periodic.augmentationQuasiIso` | Identify degree-zero homology with `k[ε] / (ε)` and use `range_epsEnd_eq_ker` in positive chain degrees. |
| `ChainComplex/DualNumber/Periodic/Projective` | `DualNumber.Periodic.termProjective` | Rewrite every term using `complex_X` and use projectivity of the regular module. |
| `ChainComplex/DualNumber/Periodic/Projective` | `DualNumber.Periodic.residueModule_not_projective` | Show that a section of the residue quotient would force epsilon to vanish over a nontrivial field. |
| `ChainComplex/DualNumber/Periodic/Projective` | `DualNumber.Periodic.residueModule_projectiveDimension_eq_top` | Descend any finite projective-dimension bound through the periodic self-syzygy until it contradicts nonprojectivity. |
| `ChainComplex/DualNumber/Periodic/Injective` | `DualNumber.Periodic.termInjective` | Rewrite each term by `complex_X` and use the canonical self-injectivity instance for the regular module. |
