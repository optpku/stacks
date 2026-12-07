# API Rationale: Lemma 15.116.13

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.polynomial_spec` | The defining polynomial identity is the common computational rule for the Kummer and Artin--Schreier presentations. |
| `KummerArtinSchreier.addFormula` | The addition formula describes how parameters compose and is exposed independently of primitive-root assumptions. |
| `KummerArtinSchreier.exists_of_isPrimitiveRoot` | A primitive root of unity yields the required quotient presentation, with coefficients retained as existential witnesses. |
| `KummerArtinSchreier.addFormula_of_isPrimitiveRoot` | The primitive-root specialization eliminates routine hypothesis transport in the main finite-level calculation. |
| `KummerArtinSchreier.IsQuotient.exists_coefficients` | The quotient predicate exposes coefficient witnesses without making a particular coefficient tuple part of canonical data. |
| `KummerArtinSchreier.IsQuotient.quotient_eq` | The quotient-field equality is the structural specification of an `IsQuotient` witness. |
| `KummerArtinSchreier.IsQuotient.hasQuotientIdentity` | The quotient presentation implies the normalized algebraic identity used by additive formulas. |
| `KummerArtinSchreier.HasQuotientIdentity.addFormula_mul` | The multiplicative form of the addition law is isolated for power-lattice and valuation computations. |
| `KummerArtinSchreier.IsQuotient.map` | Quotient presentations transport along compatible field maps, making the abstraction stable under base change. |

Polynomial computations, existential quotient presentations, their normalized identity, and map
transport are separate layers.  Coefficients and primitive-root witnesses remain explicit or
existential because no canonical choices exist.
