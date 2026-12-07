# Example 15.62.1 integration

This facade recalls the bounded-below chain-complex Tor spectral-sequence owner and has no local
proof debt.

| Recalled API | Design reason |
|---|---|
| `TorSpectralSequence.existsFirst` | Proposition-valued existence owns the homology-first page-two formulation without selecting a persistent filtered-complex witness. |
| `TorSpectralSequence.existsSecond` | A separate existence theorem owns the terms-first page-one formulation because its page and differential contracts differ from the first filtration. |
| `TorSpectralSequence.existsPair` | Joint existence is useful without asserting a noncanonical identification between the two spectral sequences. |
| `TorSpectralSequence.IsFirst` | The first-sequence contract packages page and convergence properties independently of the existential construction used to obtain it. |
| `TorSpectralSequence.IsSecond` | The second contract is distinct so callers can consume its page-one and differential behavior without carrying the first sequence. |
| `TorSpectralSequence.IsBoundedBelow` | Boundedness is an explicit homological-indexing predicate because it is a hypothesis on the input complex, not canonical ambient structure. |

Detailed page, convergence, and concrete-data rationales remain in the owner debt file.
