# Example 15.69.3 integration

This example recalls the reusable one-sided periodic resolution over the dual numbers.  The owner
uses an `Nat`-indexed chain complex because it canonically models the source's cohomological
complex in nonpositive degrees and lets Mathlib own the complex shape.

## Recalled API and design reason

| API | Why it is recalled |
| --- | --- |
| `DualNumber.residueModule` | Fixes `M = k[epsilon]/(epsilon)` using the canonical residue ideal owner. |
| `DualNumber.Periodic.complex` | Exposes the explicit periodic free complex while delegating shape and zero composites to `alternatingConst`. |
| `DualNumber.Periodic.augmentation` | Uses the canonical quotient map in degree zero and the generic single-complex universal property. |
| `DualNumber.Periodic.augmentationQuasiIso` | States that the explicit augmentation is a resolution; it is an instance attached to this fixed map. |
| `DualNumber.Periodic.termProjective` | Supplies projectivity of every regular-module term without chapter-local instance reconstruction. |
| `DualNumber.Periodic.residueModule_projectiveDimension_eq_top` | Records the invariant conclusion that periodicity does not imply finite projective dimension. |

The facade contains no theorem body or data definition.  Concrete complex and augmentation data
are owned and audited in `ReasLib/Algebra/Homology/ChainComplex/DualNumber`; all unresolved work in
this file is therefore upstream proposition-valued proof debt.
