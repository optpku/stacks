# Proof Debt: Kummer--Artin--Schreier Power Lattices

This manifest covers the reusable principal-power lattice API for tags `09F6` and `09F7`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.PowerLattice.mem_principal_iff` | Use singleton-span membership and translate scalar multiplication through the algebra map. | `:= sorry` proposition |
| `KummerArtinSchreier.PowerLattice.mul_mem` | Multiply the two coefficient factorizations and apply the integral-power addition law. | `:= sorry` proposition |
| `KummerArtinSchreier.PowerLattice.associated_pow_mul_mem` | Convert the associated element into a unit times `π ^ e`, raise to `p`, and absorb the unit into the coefficient. | `:= sorry` proposition |
| `KummerArtinSchreier.PowerLattice.mulLaw_sub_add_mem` | Simplify the nonlinear difference and apply the associated-power multiplication theorem. | `:= sorry` proposition |

## Data audit

`principal` is the explicit singleton span of the integral power of `algebraMap B M π`.  It has no
chosen coefficient or hidden witness, and its bottom-of-file `#print axioms` command audits the
data owner.  Every deferred declaration in this leaf is proposition-valued.

