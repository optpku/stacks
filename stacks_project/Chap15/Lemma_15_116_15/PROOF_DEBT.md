# API Rationale: Lemma 15.116.15

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.FiniteLevel.BaseChange.exists_totallyRamified` | At a fixed finite level, the base-change hypotheses yield a totally ramified extension serving as a weak solution witness. |
| `KummerArtinSchreier.FiniteLevel.BaseChange.exists_totallyRamified_of_extension` | The DVR-extension view accepts existing ring-level tower data without re-encoding it as fields. |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange` | The on-base-change predicate bundles exactly the compatibility conditions needed at one finite level. |
| `KummerArtinSchreier.FiniteLevel.IsExtension.OnBaseChange.toAfterBaseChange` | The conversion theorem transports the condition to the post-base-change presentation without duplicating its laws. |
| `DVR.Field.IsTotallyRamified` | Total ramification is the generic property of the produced field extension. |
| `IsWeakSolutionFor` | The result targets the common weak-solution interface consumed by the global elimination argument. |

Finite-level compatibility is proposition-valued; the resulting extension is existential.  Field
and DVR-extension entry points coexist to avoid forcing callers through nondefinitional algebra-map
conversions.
