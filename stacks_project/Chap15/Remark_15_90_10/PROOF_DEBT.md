# API Rationale: Remark 15.90.10

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing` | Object structure containing the base-change module, principal-localization modules, and overlap isomorphisms. |
| `LocalizedModule.Away.FormalGluing.Hom` | Explicit compatible family of component morphisms. |
| `LocalizedModule.Away.FormalGluing.instCategory` | Canonical category structure induced componentwise from those morphisms. |
| `LocalizedModule.Away.FormalGluing.ofModuleFunctor` | Canonical functor sending an `R`-module to its formal-gluing datum. |
| `LocalizedModule.Away.FormalGluing.h0Functor` | Degree-zero/equalizer functor recovering an `R`-module from gluing data. |

Objects, morphisms, category laws, and the two functors are separate concrete owners.  The facade
does not define a second category or infer gluing data from an equivalence proposition.
