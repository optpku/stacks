# API Rationale: Lemma 15.123.1

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Determinant.equiv_canonical` | For an admissible rank-zero complex, the determinant-line equivalence sends the canonical element to the expected target, fixing normalization. |
| `CochainComplex.Determinant.line` | The alternating tensor product of term determinants is named invertible-line data for a bounded complex. |
| `CochainComplex.Determinant.IsAdmissible` | Admissibility is a property of a complex or morphism ensuring the determinant construction is defined without arbitrary splittings. |
| `CochainComplex.Determinant.kernelDifferential` | The kernel-differential object packages the cycles/boundaries contribution used to construct the canonical determinant map. |
| `CochainComplex.Determinant.IsRankZero` | Rank-zero is a separate numerical condition controlling existence of a canonical element in the line. |
| `CochainComplex.Determinant.canonical` | The canonical determinant element is explicit relative to the admissibility and rank-zero hypotheses. |
| `CochainComplex.Determinant.IsRankZero.source` | Rank-zero data on the complex supplies the corresponding condition on the source object used by the map construction. |
| `CochainComplex.Determinant.equiv` | An admissible quasi-isomorphism induces a determinant-line equivalence, the invertible transport interface. |
| `CochainComplex.Determinant.map` | The underlying linear map is exposed separately for composition and elementwise formulas. |

Line data, admissibility, rank, canonical element, and morphism transport are separate layers.  The
normalization theorem prevents alternative sign conventions, and no bases or splittings are chosen
in the public API.
