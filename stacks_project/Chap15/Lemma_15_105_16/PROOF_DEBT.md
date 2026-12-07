# API Rationale: Lemma 15.105.16

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.WeaklyEtale.tfae` | The source check records the three equivalent field-algebra conditions in their exact order. |
| `typed specialization of Algebra.WeaklyEtale.etale_of_fg_subalgebra` | Every finitely generated subalgebra receives etale structure without selecting a filtered-colimit presentation. |
| `Algebra.WeaklyEtale.iff_tensorSquareMul_flat` | Over a field, base flatness is automatic, so tensor-square multiplication flatness alone characterizes weak etaleness. |
| `Algebra.WeaklyEtale.of_indEtale` | A raw filtered-colimit presentation produces the canonical weakly-etale class. |
| `Algebra.WeaklyEtale.indEtale` | The converse existentially obtains an ind-etale presentation without storing it in the class. |
| `Algebra.WeaklyEtale.iff_indEtale` | The bidirectional rewrite is the direct interface for presentation-based arguments. |
| `Algebra.WeaklyEtale.etale_of_fg_subalgebra` | The atomic subalgebra theorem isolates the finite-stage consequence used in residue-field arguments. |

`RingHom.IndEtale.Raw` remains presentation data, while `WeaklyEtale` is the invariant class.  The
owner exposes both directions and their equivalence so no arbitrary colimit witness becomes global
data.  The finitely generated subalgebra theorem avoids a same-universe finite-stage wrapper.
