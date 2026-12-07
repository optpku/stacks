# Lemma 15.12.5 API and proof debt

## API design

| Declaration | Role | Design reason |
| --- | --- | --- |
| `RingPairCat.pairHenselization_preservesFilteredColimits` | source-facing specialization | Pair henselization is already the canonical `henselianPairInclusion.leftAdjoint`; the theorem records only the filtered-colimit view needed by the source. The generic owner is `Adjunction.leftAdjoint_preservesColimits`, so no second henselization functor or preservation datum is introduced. |

The local `henselianPairInclusion.IsRightAdjoint` instance is a justified elaboration pin: it is
the canonical instance proved in Lemma 15.12.1 and is required to name the chosen left adjoint in
the statement. It does not add a mathematical hypothesis or expose a choice to callers.

## Exact proof-unit manifest

- `RingPairCat.pairHenselization_preservesFilteredColimits`
  - file: `stacks_project/Chap15/Lemma_15_12_5.lean`
  - status: `:= sorry`
  - route: obtain preservation of all colimits from the adjunction, then infer preservation of
    filtered colimits.
