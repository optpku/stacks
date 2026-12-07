# Proposition 15.49.2 integration

This chapter entry directly recalls both the source specialization and its generic owner and has no
local proof debt.

| Recalled API | Design reason |
|---|---|
| `regularRingMap_specialFiber_formallySmooth_tfae_of_completeLocal` | The complete-local theorem exactly matches the source and preserves its four `List.TFAE` clauses while discharging completion-map regularity from canonical completeness. |
| `regularRingMap_specialFiber_formallySmooth_tfae_of_regular_completion` | The generic owner is recalled separately so downstream code can retain an explicit regular completion-map hypothesis without acquiring complete-local assumptions. |
