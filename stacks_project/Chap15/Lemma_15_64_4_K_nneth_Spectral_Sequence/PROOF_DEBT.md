# Lemma 15.64.4 integration

This facade recalls the bounded Kunneth spectral-sequence owner for tag `0H7Z`; it contains no local
truncation-filtration data or proof debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.exists_kunnethDerivedTensorSpectralSequence` | The tagged theorem remains proposition-valued existence because the filtered model and spectral sequence are not canonical persistent data. |
| `CategoryTheory.boundedDerivedTensorCohomology` | Naming the bounded derived-tensor cohomology object gives the abutment one stable owner and avoids repeating a long derived expression. |
| `CategoryTheory.kunnethDerivedTensorPageTwo` | The page-two owner packages the full Tor direct-sum formula together with its zero region and indexing convention. |
| `CategoryTheory.ConvergesToDerivedTensorCohomology` | A dedicated convergence contract separates the abutment assertion from page-two identification and construction witnesses. |
| `CategoryTheory.ConvergesToDerivedTensorCohomology.spec` | The focused specification projection exposes the degreewise convergence statement without requiring clients to unfold the contract. |
| `CategoryTheory.IsKunnethDerivedTensorSpectralSequence` | The aggregate contract bundles boundedness, page two, and convergence for one witness while keeping existence external. |
| `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.spec` | The main specification projection provides the source-facing combined statement as a stable theorem rather than structure-field unfolding. |
| `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.isBounded` | Boundedness is independently accessible because reindexing and convergence arguments often require only this component. |
| `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.pageTwoIso` | The page-two isomorphism is a named projection for calculations, preserving the canonical module structures and indexing. |
| `CategoryTheory.IsKunnethDerivedTensorSpectralSequence.converges` | The convergence projection lets abutment consumers avoid carrying page-two rewrite data. |

All current construction debt is recorded against the ReasLib Kunneth leaf.
