# API Rationale: Definition 15.125.5

| Recalled API | Design reason |
|---|---|
| `IsBezout` | Bezout rings are represented by the standard ideal-theoretic class that every finitely generated ideal is principal. |
| `IsElementaryDivisorDomain` | The elementary-divisor-domain class packages existence of diagonal reduction for all finite matrices. |
| `Matrix.smithNormalDiagonal` | The Smith-normal diagonal is explicit matrix data encoding the divisibility chain of invariant factors. |
| `Matrix.HasElementaryDivisorDiagonal` | Existence of a suitable diagonal is a proposition separated from any selected diagonal or change-of-basis matrices. |
| `Matrix.hasElementaryDivisorDiagonal_of_smithNormalDiagonal` | A concrete Smith-normal witness yields the proposition-level elementary-divisor property. |
| `isBezout_of_isElementaryDivisorDomain` | Elementary divisor domains canonically satisfy the weaker Bezout property. |
| `isElementaryDivisorDomain_of_isPrincipalIdealRing` | A principal ideal domain supplies the stronger elementary-divisor structure. |

Ring classes, explicit diagonal data, and existence properties are kept distinct.  Smith witnesses
are used locally; no canonical diagonalization is installed globally where row and column operations
are nonunique.
