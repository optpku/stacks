# API Rationale: Lemma 15.96.4

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.Derived.functor` | Quasi-isomorphism preservation descends eta to a concrete derived-category functor. |
| `CochainComplex.BerthelotOgus.Int.Derived.comparison` | The natural comparison from the original object to derived eta is explicit transformation data. |
| `CochainComplex.BerthelotOgus.Int.Derived.map_toDerived` | This compatibility equation states that the derived functor agrees with the chain-level map after localization. |

The descended functor and comparison are data; agreement with the chain construction is a separate
law. This gives downstream derived proofs an auditable functor without exposing localization
implementation details.
