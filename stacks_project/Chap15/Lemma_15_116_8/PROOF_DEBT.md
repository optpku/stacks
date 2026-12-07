# API Rationale: Lemma 15.116.8

| Recalled API | Design reason |
|---|---|
| `DVR.Kummer.not_mem_powerRange` | A nonpower residue parameter stays outside the relevant power range, supplying the irreducibility obstruction in its weakest elementwise form. |
| `DVR.Kummer.normalization_eq_rootRing` | The explicit Kummer root ring is identified with the normalization so later DVR statements can use either presentation. |
| `DVR.Kummer.rootRing_isDVR` | The explicit quotient model receives a DVR instance independently of its identification with normalization. |
| `DVR.Kummer.rootRing_weaklyUnramified` | Weak unramifiedness is stated directly for the root-ring extension, the local property needed for solution construction. |
| `DVR.Kummer.IsResidueNonpower` | The residue nonpower condition is named as a predicate because it is shared by irreducibility, DVR, and ramification theorems. |
| `DVR.Kummer.polynomial` | The Kummer polynomial is canonical data determined by the parameter and exponent. |
| `DVR.Kummer.RootExtension` | The quotient field extension has a stable named carrier for Galois and ramification APIs. |
| `DVR.Kummer.root` | The distinguished quotient root supports generation and defining-equation computations. |
| `DVR.Kummer.RootRing` | The integral quotient model is named separately from the field extension to expose normalization properties. |
| `DVR.Kummer.polynomial_irreducible` | Irreducibility is an atomic consequence of the residue nonpower hypothesis and establishes the expected field degree. |
| `DVR.Kummer.normalization_isDVR` | The normalization view receives a direct DVR theorem so callers need not transport through the root-ring equality. |
| `DVR.Kummer.normalization_weaklyUnramified` | Weak unramifiedness is likewise exposed on the normalization presentation used by base-change solutions. |

The API keeps predicate, polynomial, integral and field carriers, distinguished root, and structural
theorems separate.  Both explicit-root and normalization views are supported because construction
proofs and branchwise ramification proofs naturally use different presentations.
