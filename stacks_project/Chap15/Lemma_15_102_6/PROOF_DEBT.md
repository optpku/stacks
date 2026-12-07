# API Rationale: Lemma 15.102.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.comparison_isIso` | The main theorem attaches invertibility to the canonical pro-comparison under explicit boundedness and finite-term hypotheses. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.comparison_isIso` | The typed check preserves the exact Noetherian, two-sided bounded, and termwise finite source assumptions. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.complex` | The ideal-power subcomplex is exposed for concrete degreewise computations. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.complexStep` | Its transition map owns inclusion between successive powers at the complex level. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.stage` | A derived-tensor stage is public so its construction can be compared independently of the tower. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.step` | The derived transition centralizes functoriality in the ideal-power inclusion. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.system` | Derived stages and transitions form the source sequential system. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.singleStage` | The one-object complex representing `I^(n+1)` is reusable input to the two-variable derived tensor. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.standardStage` | The concrete subcomplex stage is kept as a distinct target model. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.standardSystem` | The standard stages form the comparison's target inverse system. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.tensorMap` | The stagewise map from the derived tensor model to the subcomplex model is the computational core. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.comparisonApp` | The component morphism is exposed for pointwise formulas and `IsIso` reasoning. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.comparisonNatTrans` | Naturality across stages is bundled once as a transformation. |
| `CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex.Positive.comparison` | The sequential representative packages the natural transformation in pro-compatible form. |
| `CategoryTheory.Pro.SequentialHom.ofNatTrans` | The generic constructor converts a stagewise natural transformation to a sequential pro-representative. |
| `CategoryTheory.Pro.SequentialHom.toHom` | Quotienting the representative yields the actual pro-category morphism used by the isomorphism theorem. |

The derived and concrete systems are intentionally distinct, connected by explicit tensor and
comparison maps.  Using the two-variable derived tensor owner avoids chapter-local monoidal models.
Boundedness and finiteness stay ordinary theorem inputs because they concern the chosen complex.
