# Lemma 15.46.4 recall audit

| Recalled API | Design reason |
| --- | --- |
| `KaehlerDifferential.CharP.SubfieldMap.iInf_ker_eq_bot` | Owns clause (1) at the level of canonical Kähler maps and their kernels. |
| `FieldExtension.Frobenius.subfield_eq_iInf_compositum_toSubfield` | Preserves clause (2) in the source's `IntermediateField.toSubfield` presentation. |
| `FieldExtension.Frobenius.compositumMap` | Gives the underlying scalar-extended compositum as direct `Subfield` data. |
| `FieldExtension.Frobenius.subfield_eq_iInf_compositumMap` | Provides the cleaner lattice-level core used by the presentation theorem. |
| `FieldExtension.Frobenius.compositum_toSubfield_eq_compositumMap` | Isolates representation transport instead of duplicating the finite-dimensional argument. |
| `KaehlerDifferential.CharP.SubfieldMap.map_D` | Records how the explicit relative Kähler map acts on universal differentials. |

The Kähler and Frobenius owners are publicly imported. No p-basis witness or
finite-coordinate proof infrastructure is exported by the facade, and it has
no `:= sorry` proof units.
