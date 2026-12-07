# API Rationale: Interlude 15.116.16.2

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.PowerLattice.mulLaw_sub_add_mem` | The mixed multiplicative/additive closure law is isolated because it is the key calculation shared by descent steps. |
| `KummerArtinSchreier.PowerLattice.associated_pow_mul_mem` | Membership is invariant under the associated-unit and power manipulation used to normalize parameters. |
| `KummerArtinSchreier.PowerLattice.mem_principal_iff` | The principal membership rule turns the abstract lattice conclusion back into the divisibility statement used by the source. |

These are proposition-level calculation rules over one canonical lattice abstraction.  Units and
association witnesses remain explicit proof inputs; none is installed as global data.
