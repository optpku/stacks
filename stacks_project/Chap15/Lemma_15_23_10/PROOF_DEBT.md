# Lemma 15.23.10 API rationale

This entry recalls two independent depth thresholds and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LinearMap.moduleDepth_ge_one_of_codomain` | The degree-one statement is directly usable by torsion-free and `S1` arguments and does not force a stronger depth hypothesis. |
| `LinearMap.moduleDepth_ge_two_of_codomain` | The degree-two companion is the exact threshold used by reflexivity and `S2`. |

Both owners keep the source and codomain finite over a Noetherian local ring,
the precise context of the Hom-depth argument; the numerical depth evidence is
an explicit proposition rather than an instance.
