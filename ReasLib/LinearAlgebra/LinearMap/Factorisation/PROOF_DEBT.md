# Proof Debt: Linear-Map Factorisations

The factorisation structures, midpoint/module fields, maps, and constructors are explicit.
Their `#print axioms` audits are free of `sorryAx`; the `Submodule` owners use named
proposition-valued closure lemmas for their law fields, so their current `sorryAx` dependency is
confined to those laws.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Factorisation/Projective` | zero, addition, scalar, endpoint-projective, free/projective, and composition lemmas | Use the zero module, direct sums of projectives, the source or target itself, scalar multiplication on one leg, projective summands of free modules, and unchanged midpoints under composition. |
| `Factorisation/FiniteProjective` | finite-projective closure and finite-source upgrade | Use finite direct sums and shrink a free factorisation to the finite set of coordinates used by generators of the source. |
| `Factorisation/Dual` | `dual_property`, `dualMap_factor`, `dualMap_lsmul` | Dualize the two maps, use finite projectivity of the midpoint, and compute the dual scalar action. |

## API design

### Projective and free midpoints

| API | Design reason |
| --- | --- |
| `Factorisation.Projective` | Retains the midpoint type, module instances, two maps, and triangle law when downstream code must inspect a factorisation. |
| `Projective.ofMaps` | Builds the structure from caller-supplied data; no midpoint is selected by a theorem. |
| `Projective.mid`, `fromSource`, `toTarget`, `factor` | Stable accessors hide the nested base factorisation and keep dependent types manageable. |
| `Factorisation.Free` | Parallel structured owner for a free midpoint, needed for the free/projective equivalence. |
| `Free.ofMaps` | Explicit constructor for a supplied free factorisation. |
| `Free.mid`, `fromSource`, `toTarget`, `factor` | Stable accessors matching the projective surface. |
| `Free.toProjective` | Forgets only freeness, using the canonical `Projective.of_free` fact. |
| `FactorsThroughProjective`, `FactorsThroughFree` | `Nonempty` propositions expose existence without publishing an arbitrary midpoint as reusable data. |
| `factorsThroughProjective_zero` | Supplies the additive zero law through the zero midpoint. |
| `FactorsThroughProjective.of_projective_source` | Uses the source itself as an explicit midpoint. |
| `FactorsThroughProjective.of_projective_target` | Uses the target itself as an explicit midpoint. |
| `FactorsThroughProjective.add` | Gives additive closure through a direct-sum midpoint. |
| `FactorsThroughProjective.smul` | Gives scalar closure by modifying one leg, enabling the submodule owner. |
| `FactorsThroughFree.projective`, `FactorsThroughProjective.free` | The two atomic conversions isolate the projective-summand-of-free argument. |
| `FactorsThroughProjective.iff_free` | Source-facing symmetric criterion derived from the two conversions. |
| `FactorsThroughProjective.precomp`, `postcomp`, `comp` | Expose endpoint stability separately and together; the midpoint is unchanged. |
| `projectiveFactors` | Packages all good maps as a submodule, which is the canonical algebraic owner used by scalar ideals. |
| `mem_projectiveFactors` | Gives the definitional membership view without exposing submodule internals. |

### Finite-projective midpoints

| API | Design reason |
| --- | --- |
| `Factorisation.FiniteProjective` | Stores `Module.FiniteProjective` as one explicit property, avoiding competing finite/projective instance fields. |
| `FiniteProjective.ofMaps` | Explicit constructor from a caller-supplied midpoint and property. |
| `FiniteProjective.mid`, its finite/projective instances, and `factor` | Give canonical access to the midpoint and its two structural consequences. |
| `FiniteProjective.toProjective` | Forgets finiteness while retaining exactly the same maps. |
| `FactorsThroughFiniteProjective` | Existential proposition that hides midpoint choices. |
| `factorsThroughFiniteProjective_zero`, `FactorsThroughFiniteProjective.add`, `smul` | Establish the submodule laws using finite direct sums and unchanged legs. |
| `FactorsThroughFiniteProjective.projective` | Forgets finiteness at proposition level. |
| `FactorsThroughProjective.finite` | Shrinks a projective/free factorisation to the finitely many coordinates used by a finite source. |
| `finiteProjectiveFactors` | Algebraic submodule owner for finite-projective factorisation. |
| `mem_finiteProjectiveFactors` | Canonical membership bridge. |
| `projectiveFactors_eq_finiteProjectiveFactors` | For finite sources, records equality of the strong submodule invariants, not only pointwise equivalence. |

### Duality

| API | Design reason |
| --- | --- |
| `FiniteProjective.dual_property` | Isolates finite projectivity of the dual midpoint. |
| `FiniteProjective.dualMap_factor` | Isolates the reversed triangle equation. |
| `FiniteProjective.dualMap` | Explicitly dualizes both legs and uses only the two preceding proposition proofs. |
| `FactorsThroughFiniteProjective.dualMap` | Proposition-level consequence without exposing the structured midpoint. |
| `LinearMap.dualMap_lsmul` | Identifies dualized scalar action with scalar action on the dual, enabling ideal-level transport. |

## Concrete-data audit

All structures and constructors use caller-supplied midpoint data.  `projectiveFactors` and
`finiteProjectiveFactors` have explicit carriers; any `sorryAx` is confined to their
proposition-valued closure laws.  `FiniteProjective.dualMap` explicitly dualizes a supplied
factorisation and may inherit proof debt only through its finite-projectivity and triangle fields.
