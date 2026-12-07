# Proof debt: field-algebra properties and formal-fiber laws

## API design

| Declaration | API reason |
|---|---|
| `FieldAlgebraProperty` | A property is a universe-polymorphic predicate on a field, a commutative algebra, and their canonical structures.  It is an `abbrev` so specializing a property adds no opaque wrapper. |
| `FieldAlgebraProperty.EssFiniteTypeBaseChange` | Ground-field base change is an independent `Prop` class because some generic arguments need it without any locality or descent hypothesis. |
| `FieldAlgebraProperty.IsLocal` | Prime-local detectability is isolated as its own class, with Noetherianity required only for the tested algebra. |
| `FieldAlgebraProperty.RegularFiberAscent` | The ascent law records exactly the flat first map and regular second map used by formal-fiber comparisons. |
| `FieldAlgebraProperty.FaithfullyFlatDescent` | Closed-fiber descent is separate because it requires local maps and faithfully flatness but not the other permanence laws. |
| `FieldAlgebraProperty.SeparableExtension` | Reinterpreting an algebra over a separable algebraic ground-field extension is a distinct operation and therefore a distinct class. |
| `FieldAlgebraProperty.FormalFiberLaws` | The bundle is a convenience class extending all five independent laws; generic theorems can still request only the smaller classes they use. |
| `FieldAlgebraProperty.FormalFiberLaws.spec` | The conjunction is an explicit elimination view for consumers that need to pass all five facts as ordinary propositions. |
| `FieldAlgebraProperty.geometricallyReduced` | Geometric reducedness is exposed as the canonical field-algebra predicate and remains universe-polymorphic. |
| `FieldAlgebraProperty.geometricallyReduced.formalFiberLaws` | A named instance lets all generic P-ring theorems infer the five known permanence results. |
| `FieldAlgebraProperty.geometricallyNormal` | Geometric normality is represented directly by `Algebra.IsGeometricallyNormal`, avoiding a chapter-specific duplicate predicate. |
| `FieldAlgebraProperty.geometricallyNormal.formalFiberLaws` | The bundled instance is canonical and has no parameter beyond the property itself. |
| `FieldAlgebraProperty.serreConditionS` | The natural number `n` remains explicit because it selects the Serre condition; the displayed ground field is intentionally irrelevant to the predicate. |
| `FieldAlgebraProperty.serreConditionS.formalFiberLaws` | The instance is indexed by `n`, so typeclass search recovers the exact law package for the selected condition. |
| `FieldAlgebraProperty.cohenMacaulay` | Cohen-Macaulayness depends only on the algebra ring, but retaining the field-algebra signature makes it usable by the common formal-fiber framework. |
| `FieldAlgebraProperty.cohenMacaulay.formalFiberLaws` | The canonical instance packages its five permanence theorems once for all P-ring consumers. |
| `FieldAlgebraProperty.geometricallySerreR` | Geometric `(R_n)` is defined by testing every finite-dimensional field extension, which is the actual source semantics rather than ordinary `SerreConditionR` on the original algebra. |
| `FieldAlgebraProperty.geometricallySerreR.formalFiberLaws` | The same-universe law instance matches the current P-ring machine while the predicate itself remains universe-polymorphic. |

All law classes are `Prop`-valued.  The property abbreviations contain no selected data, and their
`#print axioms` audits are independent of the deferred proofs of the law instances.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `FieldAlgebraProperty.FormalFiberLaws.spec` | `ReasLib/RingTheory/FormalFiber/FieldProperty/Laws.lean` | Project the five inherited law instances from `FormalFiberLaws`. |
| `FieldAlgebraProperty.geometricallyReduced.formalFiberLaws` | `ReasLib/RingTheory/FormalFiber/Geometric/Reduced.lean` | Bundle base change, locality, regular ascent, flat descent, and separable-extension results for geometric reducedness. |
| `FieldAlgebraProperty.geometricallyNormal.formalFiberLaws` | `ReasLib/RingTheory/FormalFiber/Geometric/Normal.lean` | Bundle the corresponding geometric-normality permanence results. |
| `FieldAlgebraProperty.serreConditionS.formalFiberLaws` | `ReasLib/RingTheory/FormalFiber/Serre.lean` | Bundle the five permanence results for `SerreConditionS _ n`. |
| `FieldAlgebraProperty.cohenMacaulay.formalFiberLaws` | `ReasLib/RingTheory/FormalFiber/CohenMacaulay.lean` | Bundle the five Cohen-Macaulay permanence results. |
| `FieldAlgebraProperty.geometricallySerreR.formalFiberLaws` | `ReasLib/RingTheory/FormalFiber/GeometricallySerre.lean` | Prove and bundle the five laws for geometric `SerreConditionR _ n`. |

