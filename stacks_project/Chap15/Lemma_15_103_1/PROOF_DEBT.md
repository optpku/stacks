# API Rationale: Lemma 15.103.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.ExtQuotient.positiveTower` | The positive ideal-power Ext stages are bundled once with the `n + 1` convention and canonical transitions. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtQuotient.IsPowerTorsionAbove` | Uniform higher-Ext torsion is a named predicate because it is the exact reusable hypothesis behind essential constancy. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtQuotient.exists_essentiallyConstantCone` | The theorem existentially supplies a cone exhibiting eventual constancy without selecting comparison isomorphisms globally. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtQuotient.exists_limitCone` | The limit companion packages the ambient Ext module as a limit only after the torsion criterion is available. |

The tower and torsion predicate are independent public inputs; cone existence and limit existence are
separate consequences because essential constancy is useful without committing to a particular limit
presentation.  Existential packaging preserves choice-free concrete data.
