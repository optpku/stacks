# API Rationale: Lemma 15.127.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.exists_boundedFiniteFree_subobject_containing` | A finite collection of elements is contained in a bounded termwise finite-free subcomplex, with the subobject returned existentially. |
| `HomologicalComplex.IsTermwiseFiniteFree` | Termwise finite freeness is a named predicate independent of chosen bases in each degree. |

The theorem chooses a subcomplex only inside the proof that needs it and does not select bases.
Boundedness and termwise finite freeness remain structural properties of the witness.
