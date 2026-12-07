# Content ideals under universally injective maps: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsContentIdeal.map_of_universallyInjective` | 5/5 | Universal injectivity is the tensor-stable core that reflects membership modulo every competing ideal.  Keeping it separate from flat/local criteria lets any future source of universal injectivity reuse the transport theorem. | `:= sorry` |

The particular linear map, content proof, and universal-injectivity proof are
explicit parameters because none is canonical instance data.  Source and target
modules use independent universes.  No flatness assumption is imposed here:
flatness is only one way to establish the quotient injectivity used by the
proof.

## Exact proof-unit manifest

`IsContentIdeal.map_of_universallyInjective` is declared in
`ReasLib/Algebra/Module/ContentIdeal/Map.lean` with body exactly `:= sorry`.
The proof route maps `hI.mem`, then uses universal injectivity of the quotient
map to reflect membership for the minimality clause.

The universally-injective transport proof existed in the historical source
and is being moved without changing its mathematical assumptions.
