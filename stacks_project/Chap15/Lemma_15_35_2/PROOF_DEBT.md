# Lemma 15.35.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.IsGeometricallyRegular.localizedPolynomial_map_flat` | Recalls clause (1) for the canonical localized polynomial map. |
| `Algebra.IsGeometricallyRegular.localizedPolynomial_closedFiber_regular` | Recalls clause (2) for the canonical closed fiber of that same map. |
| `RingHom.LocalTarget.mapAtClosedPoint` | Makes the underlying localization map discoverable without reconstructing it in the chapter. |

Both conclusions share the explicit polynomial presentation, finite residue
subextension, and differential-basis hypotheses. The chapter adds no chosen
basis or alternative localization/fiber construction.
