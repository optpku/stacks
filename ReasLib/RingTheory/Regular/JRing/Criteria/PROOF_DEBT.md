# Proof debt: equivalent criteria for J-2 rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ2Ring.HasResidueModels` | Names the residue-field condition as a proposition so it can be reused independently of the equivalence theorem.  `Nonempty (IsJ0Ring.FiniteFractionModel ...)` faithfully expresses existence without selecting a model as public data. |
| `IsJ2Ring.iff_finiteType_domain_isJ0` | Exposes the finite type domain criterion atomically; consumers needing only this formulation do not depend on the larger `TFAE`. |
| `IsJ2Ring.iff_finite_isJ1` | Exposes the finite-algebra criterion atomically and uses `Module.Finite` as the canonical finite-algebra hypothesis. |
| `IsJ2Ring.iff_hasResidueModels` | Connects `J-2` directly to finite purely inseparable residue extensions and their compatible fraction-field models. |
| `IsJ2Ring.characterizations` | Retains the source's four-way `List.TFAE` as a compact compatibility summary after the three reusable equivalences have been split out. |

The universe parameter on `IsJ2Ring` and `HasResidueModels` is intentional: finite type algebras and
residue extensions may live in a different universe from the base.  Prime ideals, field structures,
finiteness, and purely inseparable extension facts are canonical typeclass inputs.  The model itself
is only asserted to exist, so no concrete carrier or embedding in this file depends on deferred
proofs.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ2Ring.iff_finiteType_domain_isJ0` | `ReasLib/RingTheory/Regular/JRing/Criteria.lean` | Reduce arbitrary finite type algebras to prime quotients and use the J-0 transfer API. |
| `IsJ2Ring.iff_finite_isJ1` | `ReasLib/RingTheory/Regular/JRing/Criteria.lean` | Compare finite algebras with the finite type definition of `J-2` and the prime-quotient criterion for `J-1`. |
| `IsJ2Ring.iff_hasResidueModels` | `ReasLib/RingTheory/Regular/JRing/Criteria.lean` | Construct and consume finite `J-0` models of finite purely inseparable residue-field extensions. |
| `IsJ2Ring.characterizations` | `ReasLib/RingTheory/Regular/JRing/Criteria.lean` | Assemble the three atomic equivalences into the source-facing four-way `List.TFAE`. |

`IsJ2Ring.HasResidueModels` is an explicit `Prop` definition and has no proof placeholder.

