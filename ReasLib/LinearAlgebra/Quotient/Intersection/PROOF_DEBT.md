# Restricted quotient intersection API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Submodule.Quotient.ker_eq_comap` | `promote` | This is the exact rewrite boundary between Mathlib's `ker_domRestrict`, `ker_restrictScalars`, and `ker_mkQ` results. |
| `infEquivKer` | `promote` | The native lattice intersection `p ⊓ P.restrictScalars R` is the canonical Mathlib-level owner.  Bases, finiteness, rank, and exactness arguments can consume its first-class equivalence with the restricted kernel without choosing a subtype presentation. |
| `comapEquivKer` | `promote` | Graded-submodule callers often already own `p.comap (P.restrictScalars R).subtype`; this thin bridge composes `Intersection.toInf` with `infEquivKer` instead of duplicating quotient data. |
| `map_ker_eq_inf` | `promote` | The ambient image of the restricted kernel is the native intersection `p ⊓ P.restrictScalars R`, so rank and finite-generation consumers can stay at Mathlib's canonical submodule level. |
| `infEquivKer_coe` / `infEquivKer_symm_coe` | `promote` | Both directions of the canonical equivalence preserve the represented element of `M`; downstream code need not unfold equality transports. |
| `comapEquivKer_coe` / `comapEquivKer_symm_coe` | `promote` | The source-facing bridge is also symmetric under coercion, so callers can move between native carriers without one-off subtype extensionality lemmas. |
| `LinearMap.ker_domRestrict`, `LinearMap.ker_restrictScalars`, `Submodule.ker_mkQ` | `reuse_existing` | Mathlib already computes each individual kernel layer; ReasLib only composes those canonical facts. |
| `Submodule.Intersection.toInf` / `swapEquiv` | `reuse_existing` | The quotient-independent carrier bridge is centered on Mathlib's ambient `p ⊓ q`; `swapEquiv` remains available when a caller directly compares the two subtype owners. |

## API design reasons

- The owner is `Submodule.Quotient`, not a graded namespace.  The mathematics uses only an
  `R`-submodule `p`, an `S`-submodule `P`, and a scalar tower on `M`; deleting the grading family,
  index, `DecidableEq`, decomposition, and finiteness assumptions strictly enlarges reuse without
  changing the statement.
- `[Ring R]`, `[Ring S]`, and `[IsScalarTower R S M]` are the assumptions required by Mathlib's
  quotient and restricted-scalar maps.  No polynomial, commutativity, Noetherian, or division-ring
  assumption is imposed at this layer.
- `P` remains owned by `S`.  The API uses `P.restrictScalars R` only at the intersection boundary,
  so it models the common change-of-scalars situation instead of replacing the original submodule.
- `p` and `P` are explicit because they determine the source and target carriers.  The rings,
  module, actions, and scalar tower are coherent ambient structure and remain inferable.
- `infEquivKer` is the canonical data owner because its source is the ambient lattice object.
  `comapEquivKer` is deliberately one layer thinner: it first applies `Intersection.toInf` and then
  delegates to the canonical owner.  There is no parallel raw `LinearMap` API; callers use
  `.toLinearMap` on the equivalence when that form is required.
- Both equivalences are assembled from explicit quotient-independent carrier data and the single
  named `ker_eq_comap` cast.  That theorem is a rewrite boundary, not the computational definition
  of a map, so its deferred proof cannot hide a chosen quotient representative.
- `map_ker_eq_inf` deliberately exposes the ambient `p ⊓ P.restrictScalars R` presentation.  The
  subtype equivalence remains available for callers that need a bundled linear equivalence, while
  ordinary lattice/rank APIs can consume the canonical intersection directly.
- `#print axioms` audits show `sorryAx` only through the named kernel equality and ambient
  coercion laws.  Both equivalences are assembled with `LinearEquiv.ofEq` from explicit Mathlib
  carrier data; no quotient representative is selected.
- No instance or notation is introduced.  The equivalence is an object selected by `p` and `P`, not
  an inference fact, and the existing `comap`, `ker`, and `mkQ` notation already expresses the
  mathematics clearly.
- The short leaf name `Intersection` sits under the stable mathematical owner
  `LinearAlgebra.Quotient`.  It imports only Mathlib and lower ReasLib owners and never a chapter.
- `Mathlib.Tactic.CrossRefAttribute` is imported privately for declaration metadata; consumers of
  the quotient API should not acquire command infrastructure through a public import edge.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `ker_eq_comap` | Compose `LinearMap.ker_domRestrict`, `LinearMap.ker_restrictScalars`, and `Submodule.ker_mkQ`. |
| `map_ker_eq_inf` | Rewrite with `ker_eq_comap` and Mathlib's `map_comap_subtype`. |
| `infEquivKer_coe` | Reduce `toInf`, `inf_comm`, and the kernel equality cast to the represented ambient element. |
| `infEquivKer_symm_coe` | Compute the inverse canonical equivalence through the same carrier transports. |
| `comapEquivKer_coe` | Compose `Intersection.toInf_coe` with `infEquivKer_coe`. |
| `comapEquivKer_symm_coe` | Compose the inverse canonical computation with `Intersection.toInf_symm_coe`. |
