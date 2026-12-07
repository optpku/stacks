# Intersection subtype API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Submodule.Intersection.toInf` | `promote` | The canonical carrier is the native lattice intersection `p ⊓ q`; this map transports the `q`-owned `p.comap q.subtype` presentation to that carrier. |
| `Submodule.Intersection.swapEquiv` | `promote` | This is the thin carrier-swap equivalence obtained by composing the two ambient bridges.  Callers needing a `LinearMap` use `.toLinearMap`; no parallel raw-map owner is introduced. |
| `toInf_coe` / `toInf_symm_coe` | `promote` | Both directions preserve the represented element of `M`; naming both rules prevents downstream proofs from unfolding `equivSubtypeMap` and equality transport. |
| `swapEquiv_coe` / `swapEquiv_symm` | `promote` | The computation rule makes the swap usable under ambient coercions, while the symmetry rule supplies the unique canonical inverse instead of a second reverse API family. |
| `Submodule.equivSubtypeMap` / `Submodule.map_comap_subtype` | `reuse_existing` | Mathlib already owns the subtype-to-map data and the equality to `p ⊓ q`; ReasLib only fixes the two orientations and their ambient computation surface. |

## API design reasons

- `p ⊓ q` is the mathematical object owner.  `p.comap q.subtype` and `q.comap p.subtype` are
  implementation-level subtype presentations, so they are bridges rather than a competing
  intersection structure.
- `toInf` keeps `p` and `q` explicit because exchanging them changes both the subtype presentation
  and the ordered lattice expression; all ring/module parameters remain inferable.  There is no
  separate `toInf_swap`: the opposite orientation is `toInf q p`, followed by the canonical
  `inf_comm` transport when the ordered target must remain `p ⊓ q`.
- The non-`Prop` data is built from Mathlib's `equivSubtypeMap`, `map_comap_subtype`, and
  `LinearEquiv.ofEq`.  No representative, local instance, notation, or choice is introduced by
  this leaf beyond canonical data inherited from Mathlib.
- `swapEquiv.toLinearMap` is the raw-map API.  A separate `swapMap` plus inverse-law theorem would
  duplicate the same data and expose proof plumbing without increasing downstream expressiveness.
- No grading, quotient, Noetherian, finiteness, or decidable-equality assumption belongs here.  The
  same carrier transport therefore applies to rank, basis, exactness, and module-finiteness proofs
  throughout the project.
- The module imports Mathlib's `Submodule.Equiv` directly because the ambient intersection owner is
  the existing `equivSubtypeMap`; downstream users can import this leaf when they need the named
  orientation bridges.
- `Mathlib.Tactic.CrossRefAttribute` is a plain implementation import used only to attach Stacks
  metadata; it is not re-exported as part of the mathematical API.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `toInf_coe` | Compute the ambient value of `Submodule.equivSubtypeMap` and its equality cast. |
| `toInf_symm_coe` | Compute the inverse bridge using `equivSubtypeMap_symm_apply` and the equality transport. |
| `swapEquiv_coe` | Compose the two ambient computation rules and eliminate the intermediate `p ⊓ q` carrier. |
| `swapEquiv_symm` | Use the symmetric definitions and extensionality to identify the inverse with `swapEquiv q p`. |
