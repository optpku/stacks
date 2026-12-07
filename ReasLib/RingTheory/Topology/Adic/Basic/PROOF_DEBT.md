# Ideals of definition and pre-adic rings: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `TopologicalRing.Ideal.IsIdealOfDefinition` | Uses the source definition: the ideal is open and its powers are cofinal in neighborhoods of zero. |
| `TopologicalRing.Ideal.isIdealOfDefinition_iff` | Exposes the defining conjunction for rewriting without making clients unfold the predicate. |
| `TopologicalRing.Ideal.isIdealOfDefinition_of_isAdic` | Bridges Mathlib's canonical `Ideal.IsAdic` topology predicate to the source notion. |
| `TopologicalRing.IsPreadmissibleRing` | Bundles topological-ring and linear-topology laws with existential availability of an ideal of definition. |
| `TopologicalRing.IsPreadicRing` | Separately records existence of an ideal whose adic topology is the ambient topology. |
| `TopologicalRing.instIsPreadmissibleRing` | Makes the canonical implication from pre-adic to pre-admissible available to typeclass search. |

Both ring classes are Prop-valued. Their existential ideal is therefore a
mathematical property, not selected computational data; callers that need a
particular ideal must eliminate the Prop locally. `IsPreadmissibleRing` and
`IsPreadicRing` remain separate because an ideal of definition need not be
presented as the exact ambient adic topology.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Topology/Adic/Basic.lean` have bodies exactly `:= sorry`:

1. `TopologicalRing.Ideal.isIdealOfDefinition_iff`
2. `TopologicalRing.Ideal.isIdealOfDefinition_of_isAdic`
3. `TopologicalRing.instIsPreadmissibleRing`
