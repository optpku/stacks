# API Rationale: Lemma 15.97.9

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.Bockstein.cyclesLiftLocus` | The prime locus where cycles lift is a geometric set attached to the canonical reduction map. |
| `HomologicalComplex.Bockstein.operatorZeroLocus` | The zero locus of the Bockstein operator is the computable alternate description. |
| `HomologicalComplex.Bockstein.cyclesLiftLocus_eq_operatorZeroLocus` | Equality proves the geometric and operator formulations define one locus, not competing APIs. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.ideal` | The global decomposition ideal packages all degree obstructions into reusable algebraic data. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.Quotient` | The quotient by the obstruction ideal is named concrete algebra data for descent arguments. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.ideal_fg` | Finite generation supplies the quasi-compact/open-locus control needed later. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.quotientMap_surjective` | Surjectivity of the canonical quotient map is exposed directly for algebra and module transport. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.quotient_finitePresentation` | Finite presentation is the structural finiteness result needed to globalize the local decomposition. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.localizedIdeal_eq_bot_of_mem_cyclesLiftLocus` | Membership in the lifting locus exactly kills the localized obstruction ideal. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.mem_cyclesLiftLocus_of_localizedHomology_free` | Local freeness of homology gives the practical sufficient condition for cycle lifting. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.homology_finiteLocallyFree` | The final quotient construction has finite locally free homology, the reusable geometric endpoint. |

The API moves from two equivalent loci to a finite obstruction ideal, its explicit quotient, and
local/global consequences. Ideals and quotient types are concrete data; finite generation,
surjectivity, presentation, vanishing, and local freeness remain properties.
