# API Rationale: Lemma 15.90.1

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IdealPower.BaseChange.faithful_tfae` | One TFAE package for quotient-spectrum surjectivity and the three equivalent faithfulness conditions. |
| `RingHom.quotientByIdeal` | Canonical quotient-ring homomorphism used by every condition. |
| `ModuleCat.IdealPower.BaseChange.restricted` | Explicit extension-of-scalars functor restricted to ideal-power torsion modules. |

The quotient map and restricted functor are concrete data; the four-way equivalence is Prop-valued
and avoids a web of asymmetric iff declarations.
