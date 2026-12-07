# API Rationale: Remark 15.94.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.PrincipalPower.quotientSystem` | The inverse system of principal-power quotients is the canonical concrete tower on the module. |
| `CategoryTheory.ModuleCat.PrincipalPower.torsionSystem` | The parallel torsion system isolates kernels of powers and is needed to measure stabilization. |
| `CategoryTheory.ModuleCat.PrincipalPower.tateModule` | The inverse limit of the torsion system is named because it is the degree `-1` completion homology. |
| `CategoryTheory.ModuleCat.PrincipalPower.quotientSystem_isMittagLeffler` | Quotient transition maps are canonically surjective, so the Mittag--Leffler property is exposed directly. |
| `CategoryTheory.ModuleCat.PrincipalPower.shortExact_middle_isMittagLeffler_iff_torsion` | This iff identifies stabilization of the middle system exactly with the corresponding torsion condition. |

The two systems and Tate module are concrete categorical data; Mittag--Leffler and stabilization
claims are separate properties. This keeps inverse-limit objects reusable without embedding a
particular proof of eventual image stability.
