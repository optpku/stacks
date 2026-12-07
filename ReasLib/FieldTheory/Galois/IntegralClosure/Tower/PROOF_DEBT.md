# Integral-closure Galois tower proof debt

This leaf owns the concrete integral-closure tower and the decomposition/inertia restriction
maps for Stacks tag `0BSX`.

## API design

`towerMap` is the canonical map induced by the ambient field tower. The pair-dependent algebra
structure is named explicitly as `algebra` instead of being installed globally. `under` is
therefore an explicit contraction along `towerMap`. The decomposition and inertia maps are
concrete `MonoidHom.codRestrict` constructions; surjectivity remains a separate proposition and
does not choose lifts.

`branchResidueSeparable` and `branchRamificationIdx` are stable branch invariants used by later
Chapter 15 tower leaves. Their specification theorems expose the usual Mathlib predicates after
the named algebra has been installed.

## Concrete data audit

`towerMap`, `algebra`, `under`, `branchResidueSeparable`, `branchRamificationIdx`,
`decompositionHom`, and `inertiaHom` have explicit carriers and maps. A whole-declaration axiom
audit may report `sorryAx` for the proposition-valued subgroup-membership proofs passed to
`MonoidHom.codRestrict`; no map or subgroup lift is selected by a new `sorry`.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `integralClosure.Tower.towerMap_apply` | `:= sorry` | pending |
| `integralClosure.Tower.algebraMap_apply` | `:= sorry` | pending |
| `integralClosure.Tower.isScalarTower` | `:= sorry` | pending |
| `integralClosure.Tower.mem_under_iff` | `:= sorry` | pending |
| `integralClosure.Tower.under_eq` | `:= sorry` | pending |
| `integralClosure.Tower.branchResidueSeparable_iff` | `:= sorry` | pending |
| `integralClosure.Tower.branchRamificationIdx_eq` | `:= sorry` | pending |
| `integralClosure.Tower.under_smul` | `:= sorry` | pending |
| `integralClosure.Tower.restrict_mem_stabilizer` | `:= sorry` | pending |
| `integralClosure.Tower.decompositionHom_apply` | `:= sorry` | pending |
| `integralClosure.Tower.restrict_mem_inertia` | `:= sorry` | pending |
| `integralClosure.Tower.inertiaHom_apply` | `:= sorry` | pending |
| `integralClosure.Tower.map_stabilizer_eq` | `:= sorry` | pending |
| `integralClosure.Tower.decompositionHom_surjective` | `:= sorry` | pending |
| `integralClosure.Tower.map_inertia_eq` | `:= sorry` | pending |
| `integralClosure.Tower.inertiaHom_surjective` | `:= sorry` | pending |

The decomposition result combines surjective Galois restriction with prime transitivity in the
kernel extension. The inertia result refines that lift by correcting its residue action with an
element of the kernel decomposition group. These are proof obligations only; the public maps
remain the explicit restrictions defined above.
