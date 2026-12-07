# API Rationale: Lemma 15.90.6

| Recalled API | Design reason |
|---|---|
| `KoszulComplex.Cohomology.H1.extSequence_exact` | Exactness package for the low-degree Ext/Koszul-cohomology sequence. |
| `KoszulComplex.Cohomology.H1.extSequence_mono` | Monomorphism of the first map exposed for direct cancellation. |
| `KoszulComplex.Cohomology.H1.relationHomEquiv` | Explicit equivalence identifying the relation-Hom term in the sequence. |
| `KoszulComplex.Cohomology.H1.presentationIso` | Explicit presentation isomorphism for degree-one Koszul cohomology. |

The equivalence and isomorphism are concrete comparison data; mono and exactness are laws about the
already named sequence and do not select those data from propositions.
