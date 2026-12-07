# 15.57.0.2 integration

This chapter file directly recalls the bounded-above extension-of-scalars owner and has no local
proof debt.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.BoundedAbove.extendScalars_hasLeftDerived` | The owner records the change-of-rings specialization directly and keeps `R` and `A` universe-polymorphic. It asserts derived existence only, so importing the chapter does not install or select a global derived extension functor. |
