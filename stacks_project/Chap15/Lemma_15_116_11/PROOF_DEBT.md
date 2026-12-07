# API Rationale: Lemma 15.116.11

| Recalled API | Design reason |
|---|---|
| `DVR.ArtinSchreier.isGalois` | The Artin--Schreier root extension is canonically Galois, exposing the field-theoretic structure before ramification classification. |
| `DVR.ArtinSchreier.ramificationAlternatives` | The main theorem presents the mutually exclusive ramification cases without choosing a preferred case witness globally. |
| `DVR.ArtinSchreier.of_mem` | An integral parameter gives the corresponding branch property directly, isolating the easy coefficient case. |
| `DVR.ArtinSchreier.totallyRamified` | The valuation case yielding total ramification is a separate theorem for callers that already know its hypothesis. |
| `DVR.Field.IsTotallyRamified.ramificationIdx_eq_finrank` | Total ramification converts field degree to ramification index through the generic DVR field API, not an Artin--Schreier-specific duplicate. |
| `DVR.ArtinSchreier.residueCase` | The residue-extension alternative is packaged independently of the total-ramification branch. |
| `DVR.ArtinSchreier.Generator` | A normalized Artin--Schreier generator is bundled data because its element and defining equation must remain coherent. |
| `DVR.ArtinSchreier.Generator.spec` | The generator specification exposes the defining equation without unfolding its construction. |
| `DVR.ArtinSchreier.ResidueCase` | Residue-case evidence is bundled to keep the residue parameter and its separability or nontriviality laws together. |
| `DVR.ArtinSchreier.ResidueCase.spec` | The specification theorem gives the concrete residue conclusion while preserving the abstract case representation. |
| `DVR.ArtinSchreier.classify` | The final classification packages all alternatives over the canonical generator and residue-case abstractions. |

The owner separates Galois structure, normalized generator data, individual ramification cases, and
the exhaustive classification.  Existential generators and case witnesses are not installed as
instances; consumers obtain them only from the theorem branch they use.
