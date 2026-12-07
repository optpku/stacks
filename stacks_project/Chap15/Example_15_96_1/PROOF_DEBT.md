# API Rationale: Example 15.96.1

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.domainFunctor` | The eta construction's admissible domain is packaged as a functorial full subcategory rather than repeated termwise hypotheses. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.moduleProperty` | The selected module property isolates exactly the torsion-freeness condition used by the counterexample category. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.KCategory` | A named homotopy-category subcategory gives the counterexample a stable categorical ambient type. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.idealMul` | Multiplication by the ideal generator is explicit morphism data used to construct the triangle. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.idealSelfMul` | The endomorphism specialization is separately named because its cone and invertibility are central. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.idealMulIso` | The canonical isomorphism form is exposed where multiplication is invertible on the selected object. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.idealComplex` | The ideal module as a complex is concrete data, not an existential representative. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.coneComplex` | The mapping-cone complex is named so the candidate triangle is fully inspectable. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.shiftIso` | The shift identification is explicit isomorphism data needed to orient the triangle. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.triangle` | The candidate triangle is concrete data whose distinguishedness can be tested. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.imageTriangle` | Applying eta gives a second explicit triangle, allowing preservation failure to be stated exactly. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.distinguished_implies_isUnit` | This implication isolates the categorical obstruction: distinguishedness would force a known nonunit map to be invertible. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.not_distinguished` | The source triangle's failure is retained independently for comparison. |
| `CochainComplex.BerthelotOgus.Int.Counterexample.image_not_distinguished` | The final negative theorem records that the eta image does not preserve the required distinguished triangle. |

Every category, complex, morphism, isomorphism, and triangle is explicit owner data. Only
distinguishedness, invertibility implications, and their negations are Prop-valued. This preserves
the concrete counterexample rather than hiding it behind existence.
