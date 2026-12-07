# Proof Debt: Localized-Module Model Equivalence

The direct equivalence owner is constructed from Mathlib's universal localization equivalence and
scalar extension.  Its deferred obligations are only the generator specification; the equivalence
itself carries no chosen computational witness.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `LocalizedModule/Equiv` | `IsLocalizedModule.localizedEquiv_apply_mk` | Unfold `IsLocalizedModule.iso` on a canonical fraction and extend scalars without changing values. |
