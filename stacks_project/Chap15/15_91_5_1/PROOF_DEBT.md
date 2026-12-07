# API Rationale: 15.91.5.1

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloCechSequence` | The packaged `ShortComplex (ModuleCat R)` is the stable public object: it keeps the two Cech maps and their zero-composite law synchronized and lets homological consumers use the standard short-complex API. |

The underlying left map, right map, and composite-zero theorem remain primitives in the ReasLib
owner, but this source clause recalls the packaged sequence because that is the literal mathematical
object used by later exactness statements. No duplicate chapter alias or local scalar instance is
introduced, and there is no local proof debt.
