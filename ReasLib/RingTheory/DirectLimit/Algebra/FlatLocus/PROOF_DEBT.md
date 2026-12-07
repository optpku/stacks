# Direct-limit flat-locus approximation: API design and proof debt

This leaf owns finite-stage descent of flat-locus conditions for tags `05LM` and `05LT`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ring.DirectLimit.FlatLocus.exists_stage` | 5/5 | The directed system, transition maps, and compatible ideal family remain explicit data, while finite presentation is bracketed canonical structure.  The conclusion only asserts existence of a stage because no index is canonical. | `:= sorry` |
| `Ring.DirectLimit.FlatLocus.exists_stage_add` | 5/5 | The fixed algebra ideal is separated as an explicit input, and `RingHom.EssFinitePresentation` replaces the stronger algebra typeclass exactly where the source only needs essential finite presentation. | `:= sorry` |

`Preorder`, `IsDirectedOrder`, and `Nonempty` are canonical indexing structure.  Compatibility of
the ideal family is an explicit proposition rather than an instance.  The local tensor-product
right algebra is a definitional pin for the stage modules and does not enter the public parameter
list.  The first theorem requires finite presentation of both the algebra and module; the second
deliberately omits the algebra typeclass and accepts the weaker map-level hypothesis.

## Exact proof-unit manifest

Both declarations are in `ReasLib/RingTheory/DirectLimit/Algebra/FlatLocus.lean` and have bodies
exactly `:= sorry`.  Descend the finitely presented algebra/module data and the finitely many
closed-subset relations to one stage, then enlarge indices using directedness and transport the
flat-locus inclusion through the direct-limit comparison maps.
