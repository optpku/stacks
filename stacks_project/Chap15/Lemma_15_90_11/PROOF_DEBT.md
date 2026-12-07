# API Rationale: Lemma 15.90.11

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.h0Adjunction` | Bundles canonical formal gluing as left adjoint to degree-zero sections. |
| `LocalizedModule.Away.FormalGluing.h0AdjunctionUnit` | Explicit unit natural transformation for direct component computations. |
| `LocalizedModule.Away.FormalGluing.h0CounitNatTrans` | Explicit counit natural transformation. |

The unit and counit are defined before the adjunction law package; the adjunction does not select
them from existence or from a later equivalence theorem.
