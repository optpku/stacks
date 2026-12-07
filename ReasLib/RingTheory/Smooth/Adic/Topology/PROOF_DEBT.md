# Algebraic, topological, and adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.FormallySmooth.toTopologically` | Converts algebraic formal smoothness to the topological lifting property under exactly linear source topology, pre-adic target topology, and explicit continuity. |
| `RingHom.FormallyEtale.formallySmoothForAdic` | Records the stronger formally-etale specialization for every target ideal. |
| `RingHom.formallySmoothTopologically_adicSource_iff_discreteSource` | Shows that a continuous map's source adic topology can be replaced by the discrete topology used by the canonical adic predicate. |

Continuity is an explicit proof rather than an instance because it relates two
specific topology structures. `IsPreadicRing` supplies the target topological
ring laws canonically. The source-independence theorem installs both adic
topologies locally and therefore exposes no ambient topology arguments.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Smooth/Adic/Topology.lean` have bodies exactly `:= sorry`:

1. `RingHom.FormallySmooth.toTopologically`
2. `RingHom.FormallyEtale.formallySmoothForAdic`
3. `RingHom.formallySmoothTopologically_adicSource_iff_discreteSource`
