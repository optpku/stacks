# API Rationale: Interlude 15.116.16.1

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.PowerLattice.aeval_sub_mem` | Polynomial evaluation respects the power-lattice congruence, providing the algebraic closure rule needed by the finite-level argument. |
| `KummerArtinSchreier.PowerLattice.principal` | A principal power lattice is named canonical data for the one-generator case rather than repeatedly expanding an ideal-like predicate. |
| `KummerArtinSchreier.PowerLattice.mem_principal_iff` | The membership characterization is the computation rule for the principal construction and keeps divisibility details out of callers. |

The lattice constructor and its membership theorem are separated from the evaluation law: the
former is concrete reusable data, while the latter is a proposition about how Kummer--Artin--
Schreier expressions interact with it.
