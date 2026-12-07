# API Rationale: Lemma 15.96.9

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.Mul.isoOfRegular` | The explicit isomorphism identifies iterated eta with eta for `f * g`, preserving the source order and the actual divided-differential complexes. |

The regularity witnesses for `f`, `g`, and the termwise action of `f * g` stay explicit. The owner
returns concrete `Iso` data because downstream transport needs its maps, not only an existence or
`IsIso` proposition.
