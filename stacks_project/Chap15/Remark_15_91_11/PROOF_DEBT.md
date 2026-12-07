# API Rationale: Remark 15.91.11

| Recalled API | Design reason |
|---|---|
| `completionFPowerTorsionToCompletionTensor` | The explicit comparison map on all principal-power torsion is concrete data needed by the sharp completion criterion. |
| `fTorsionToAdicCompletion` | The restriction to elements killed by `f` is a smaller, ergonomic map that provides a practical sufficient condition. |
| `isBeauvilleLaszloGlueableAlong_principalAdicCompletion_iff_injective_fPowerTorsionToCompletionTensor` | This is the exact completion-tensor characterization, retained as an iff instead of only a sufficient implication. |
| `isBeauvilleLaszloGlueableAlong_principalAdicCompletion_of_injective_fTorsionToAdicCompletion` | The one-step torsion map is easier to verify in applications, so its injectivity is exposed as a sufficient condition. |
| `fTorsionToAdicCompletion_injective_iff_torsion_inf_principalPowers_eq_bot` | This translates a map-theoretic condition into the intrinsic separatedness intersection used by commutative algebra arguments. |
| `isBeauvilleLaszloGlueableAlong_of_torOne_localizedTarget_isZero` | First-Tor vanishing after localization is an independent homological sufficient criterion for glueability. |
| `torOne_extension_isTorsion'_powers_iff_torOne_localizedTarget_isZero` | The iff connects localized vanishing with principal-power torsion, allowing either representation to drive later proofs. |
| `isBeauvilleLaszloGlueableAlong_of_flat_module` | Flat modules have the required Tor vanishing canonically, so this theorem removes homological bookkeeping for the standard case. |
| `isBeauvilleLaszloGlueableAlong_of_flat_extension` | A flat target extension makes every module glueable; exposing this ring-map consequence avoids repeating the module argument. |
| `isBeauvilleLaszloGlueableAlong_principalAdicCompletion_of_isNoetherianRing` | Noetherian completion flatness supplies the common source-level specialization with no extra witness. |

Concrete maps are kept distinct from the propositions characterizing their injectivity. The
criteria progress from exact equivalences to useful sufficient conditions, and canonical structural
facts (`Module.Flat`, `IsNoetherianRing`) remain typeclass-driven rather than being repackaged.
