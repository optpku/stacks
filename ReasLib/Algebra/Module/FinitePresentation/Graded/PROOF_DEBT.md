# Graded finite presentation: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.FinitePresentation.ofWeightedGradedFlat` | 5/5 | Uses positive weights and an explicit integer-graded decomposition, the natural local form for a module over a weighted polynomial ring.  Finiteness of the variable type is enough; no chosen `Fintype` enumeration is exposed. | `:= sorry` |
| `Algebra.FinitePresentation.ofGradedFlat` | 5/5 | Owns the algebra clause with exactly the additional hypothesis `[Module.Flat R S]`; finite degree zero and the explicit detection proposition are the global descent inputs. | `:= sorry` |
| `Module.FinitePresentation.ofGradedFlat` | 5/5 | Keeps the module clause independent of algebra flatness.  It needs only `R`-flatness and `S`-finiteness of the selected graded module. | `:= sorry` |

The grading families are explicit mathematical data.  Their decomposition and
graded-smul laws are canonical structures for those selected families and are
therefore instances.  The file-local `AddAction Nat Int` fixes the standard
degree inclusion definitionally and is not exported.  `DetectsEquality` stays
an explicit proposition rather than an instance.

## Exact proof-unit manifest

Every item below is declared in
`ReasLib/Algebra/Module/FinitePresentation/Graded.lean` with body exactly
`:= sorry`:

1. `Module.FinitePresentation.ofWeightedGradedFlat`
2. `Algebra.FinitePresentation.ofGradedFlat`
3. `Module.FinitePresentation.ofGradedFlat`
