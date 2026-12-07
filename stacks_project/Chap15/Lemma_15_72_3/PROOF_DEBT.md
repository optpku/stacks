# API Rationale: Lemma 15.72.3

| Recalled API | Design reason |
|---|---|
| `Module.comp` | Module Hom-complex specialization with the source order fixed once. |
| `CategoryTheory.MonoidalClosed.Source.comp` | Generic braided closed-monoidal owner, reusable outside module categories and complexes. |
| `Module.Composition.component` | Typed homogeneous component combining tensor inclusion, composition, and projection. |
| `Module.Composition.component_tmul_apply` | Pure-tensor calculation reducing the abstract map to ordinary composition. |

The generic map, module transport, and coordinate formula remain separate API layers because
their assumptions and downstream uses differ.
