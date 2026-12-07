# Smooth lifting over henselian pairs: API design and proof debt

This leaf gives the canonical smooth-algebra lifting interface for tag `0H74`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Algebra.Smooth.exists_lift_of_henselian` | 5/5 | The theorem belongs in the namespace of the source smoothness predicate and exposes exactly the lifting property callers use. The conclusion is existential because a lift is generally nonunique; no globally chosen algebra homomorphism is introduced. | `:= sorry` |

The base map `f : S →ₐ[R] A ⧸ I` and the ideal `I` are explicit mathematical inputs. The ring,
algebra, smoothness, and henselian-pair structures are bracketed because they are canonical
ambient structure. No local scalar-tower instance or tensor-product notation leaks into the
public statement. The target ring `A` is allowed its own universe because the lifting property does
not require it to share a carrier universe with `S`.

## Exact proof-unit manifest

The only deferred declaration is
`Algebra.Smooth.exists_lift_of_henselian` in
`ReasLib/RingTheory/Smooth/Henselian.lean`, with body exactly `:= sorry`. Prove it by applying the
henselian étale-section property to a smooth presentation or smooth base change, then restrict the
resulting section to the original `R`-algebra map.
