# Lemma 15.59.7 integration

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove` | This is the coefficient-category core, separating bounded-above homological reasoning from modules. |
| `CochainComplex.isKFlat_of_boundedAbove_of_flat` | The ModuleCat companion translates degreewise `Module.Flat` and discharges canonical exact-coproduct hypotheses for ordinary algebra callers. |
