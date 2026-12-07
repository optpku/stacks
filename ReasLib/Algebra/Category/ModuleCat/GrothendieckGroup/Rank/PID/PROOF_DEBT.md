# Proof Debt: Generic Rank over a PID

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `K0.Finite.free_genericRank` | 5/5 | This is exactly where PID structure enters: the structure theorem says every finite-module class is its generic rank times `[R]`. |
| `K0.Finite.genericRankEquiv` | 5/5 | Uses `genericRank` and `free` as explicit mutually inverse functions; it avoids constructing an opaque inverse via bijectivity. |
| `K0.Finite.genericRank_bijective` | 4/5 | Preserves the source-facing theorem view while making the explicit equivalence the primary data owner. |
| `K0.Projective.free_genericRank` | 5/5 | Supplies the PID-only left inverse for projective generic rank without strengthening the domain leaf. |
| `K0.Projective.genericRankEquiv` | 5/5 | Gives the explicit `K₀(R) ≃+ ℤ` owner with `free` as its inverse, parallel to the finite-module equivalence. |
| `K0.Projective.genericRank_bijective` | 4/5 | Offers the theorem-shaped source bridge while retaining the explicit equivalence as canonical data. |
| `K0.genericRankEquiv_projectiveToFinite_apply` | 5/5 | Is the pointwise comparison used by computations after transporting both Grothendieck groups to `ℤ`. |
| `K0.projectiveToFinite_eq_viaGenericRank` | 5/5 | Owns the map-level identification and prevents chapters from rebuilding the comparison by extensionality. |

## Proof-unit manifest

Every theorem-like declaration introduced by this leaf has body `:= sorry`:

| Declaration | File |
|---|---|
| `CategoryTheory.ModuleCat.K0.Finite.free_genericRank` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRankEquiv_apply` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRankEquiv_symm_apply` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Finite.genericRank_bijective` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.free_genericRank` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.genericRankEquiv_apply` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.genericRankEquiv_symm_apply` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.Projective.genericRank_bijective` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.genericRankEquiv_projectiveToFinite_apply` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |
| `CategoryTheory.ModuleCat.K0.projectiveToFinite_eq_viaGenericRank` | `ReasLib/Algebra/Category/ModuleCat/GrothendieckGroup/Rank/PID.lean` |

Both `genericRankEquiv` declarations are explicit data. Their forward maps are
the domain-level `genericRank` homomorphisms and their inverse maps are the
parent-level `free` homomorphisms; only the inverse-law fields are proof debt.
