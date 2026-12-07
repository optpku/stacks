# Proof Debt: Noetherian Lattices

These declarations are Prop-valued consequences of Mathlib's canonical
`Submodule.IsLattice`; they introduce no carrier, representative, or other non-Prop data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Noetherian` | `Submodule.IsLattice.exists_nonzero_smul_le` | Choose finite generators of both submodules and clear their finitely many fraction-field denominators by one nonzero base-ring element. |
| `Noetherian` | `Submodule.IsLattice.smul_of_ne_zero` | Identify multiplication by a nonzero base-ring element with the existing action of the corresponding fraction-field unit on a lattice. |
| `Noetherian` | `Submodule.IsLattice.inf_of_isNoetherianRing` | Clear one lattice into the other, use Noetherianity to make the intersection finite, and enlarge the resulting nonzero scalar multiple with `Submodule.IsLattice.of_le_of_isLattice_of_fg`. |
