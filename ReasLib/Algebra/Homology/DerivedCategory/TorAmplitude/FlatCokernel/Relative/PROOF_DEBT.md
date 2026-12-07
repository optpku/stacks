# Proof Debt: Relative Flat Boundary Cokernels

| API | Design reason |
|---|---|
| `FlatCokernel.ofTorAmplitudeGEAlong_cokernel` | Transfers the absolute flat-cokernel theorem through restriction along an arbitrary ring map. |
| `FlatCokernel.ofTorAmplitudeGEAlong` | Gives the canonical opcycles form of the lower-bound theorem. |
| `FlatCokernel.ofTorAmplitudeInAlong_cokernel` | Extracts the lower endpoint of a finite relative interval for the cokernel presentation. |
| `FlatCokernel.ofTorAmplitudeInAlong` | Extracts the lower endpoint of a finite relative interval for canonical opcycles. |
| `FlatCokernel.ofTorAmplitudeGEOver_cokernel` | Specializes the relative cokernel theorem to an algebra map. |
| `FlatCokernel.ofTorAmplitudeGEOver` | Specializes the relative opcycles theorem to an algebra map. |
| `FlatCokernel.ofTorAmplitudeInOver_cokernel` | Specializes finite relative amplitude to the algebra-map cokernel presentation. |
| `FlatCokernel.ofTorAmplitudeInOver` | Specializes finite relative amplitude to canonical opcycles. |

All eight declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/FlatCokernel/Relative.lean`
are proposition-valued.  They choose no complex, cokernel, or comparison morphism; the concrete
objects and `opcyclesIsoCokernel` comparison are owned by the imported homological-complex API.
