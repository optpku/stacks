# Definition 15.55.5 integration

The chapter recalls explicit functorial data and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CharacterModule.opFunctor` | For an arbitrary ring, the character dual naturally lives over `Rᵐᵒᵖ`; this is the primary correctly generalized functor. |
| `ModuleCat.Free.counit` | The free-forget counit is the canonical functorial surjection from the free module on the underlying set. |
| `NatTrans.arrowFunctor` | Turning a natural transformation into an arrow-category functor is generic category infrastructure, so the chapter reuses it instead of defining a presentation functor locally. |
| `ModuleCat.Free.counit_mk` | The generator formula is the concrete interface used later to prove injectivity of the character-module embedding. |
| `CharacterModule.functor` | For a commutative ring the opposite action identifies with the original scalar ring, giving the shorter endofunctor view as a specialization. |
