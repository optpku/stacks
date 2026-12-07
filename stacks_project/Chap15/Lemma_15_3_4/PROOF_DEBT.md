# Lemma 15.3.4 API and proof debt

## API design

| Declaration | Role | Design reason |
| --- | --- | --- |
| `projective_of_projective_quotient_of_le_ring_jacobson` | source-facing lifting criterion | The public inputs are exactly the Jacobson containment and projectivity of `M / IM`; Noetherianity, finiteness, and flatness remain canonical typeclass hypotheses on the ambient module. The conclusion uses `Module.Projective R M`, so no parallel finite-projective structure is created. |

The proof route is deliberately factored through existing owners:
`AdicCompletion.map_has_section_of_flat_of_projective_quotient` supplies the completed splitting,
`AdicCompletion.ofTensorProductEquivOfFiniteNoetherian` identifies completion with base change,
and `Module.Projective.of_tensorProduct` performs faithfully flat descent. The temporary free and
projective instances belong only to that future proof and are not part of the API.

## Exact proof-unit manifest

- `projective_of_projective_quotient_of_le_ring_jacobson`
  - file: `stacks_project/Chap15/Lemma_15_3_4.lean`
  - status: `:= sorry`
  - route: split a completed finite-free presentation, transport projectivity across the
    completion/tensor equivalence, then descend along the faithfully flat completion map.
