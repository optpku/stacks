# API Rationale: Lemma 15.106.1

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.isReduced` | Reducedness is the first invariant consequence and is available without choosing an ind-etale presentation. |
| `Algebra.WeaklyEtale.isIntegral` | Over a field, weak etaleness implies integrality as a separate canonical algebra property. |
| `Algebra.WeaklyEtale.exists_algEquiv_prod_of_fg_subalgebra` | A finitely generated subalgebra is existentially decomposed as a finite product of finite separable extensions, avoiding a global factor choice. |
| `Algebra.WeaklyEtale.isField_iff_idempotents` | The field criterion is stated through absence of nontrivial idempotents, the exact connectedness invariant of the algebra. |
| `Algebra.WeaklyEtale.isSeparable_of_isField` | In the connected field case, separability is exposed atomically for inference. |
| `Algebra.WeaklyEtale.subalgebra` | Weak etaleness descends to subalgebras over a field, supporting maximal-subalgebra construction. |
| `Algebra.WeaklyEtale.quotient` | Quotient stability is a distinct permanence property used by reduction arguments. |
| `Algebra.WeaklyEtale.tensorProduct` | Tensor-product stability supplies the multiplicative operation needed by finite products and base change. |

The eight consequences are atomic because each has independent consumers.  Existential product
decomposition does not install factors, while reduced/integral/separable results use canonical
classes.  No finite-generation hypothesis is added except where the decomposition mathematically
requires it.
