# API Rationale: Lemma 15.94.12

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsDerivedCompleteWithRespectTo.isAdicComplete_of_isReduced` | The canonical owner combines finite generation, derived completeness, and reducedness to upgrade the regular module to classical adic completeness. Reducedness is used only to kill the nilpotent power intersection, while finite generation supplies the derived-completion comparison. |

Earlier statement-stage helpers for choosing a finite generating family, transporting the power
intersection to `IsHausdorff`, and specializing completion surjectivity were removed from the
chapter surface after their generic content moved to ReasLib. No generating family is made an
instance, and the current facade contains no local declarations or proof units.
