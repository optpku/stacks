# Henselian ideals in absolutely integrally closed rings: API design and proof debt

This leaf records the idempotent criterion for tag `0DCT` using the existing henselian-pair and
Jacobson-idempotent owners.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.henselianRing_iff_le_jacobson_and_bijective_on_idempotents` | 5/5 | This is the source-faithful criterion: it retains both Jacobson containment and bijectivity of the canonical quotient map on idempotents. The named `idempotentMap` prevents callers from rebuilding the map on subtype carriers. | `:= sorry` |
| `Ideal.henselianRing_iff_le_jacobson_and_surjective_on_idempotents` | 5/5 | Under Jacobson containment, injectivity of the quotient idempotent map is automatic. The surjectivity form is the ergonomic criterion used by lifting arguments and is kept separate from the exact source statement. | `:= sorry` |

`I : Ideal A` is explicit because the criterion concerns a selected ideal. Absolute integral
closedness is an ambient instance, as are the commutative-ring operations. The map is the canonical
`Ideal.Quotient.mk I` idempotent map, so no quotient representative or inverse function is chosen.
Both declarations are proposition-valued equivalences and introduce no concrete data.

## Exact proof-unit manifest

Both deferred declarations are in
`ReasLib/RingTheory/Henselian/AbsolutelyIntegrallyClosed.lean` and have bodies exactly `:= sorry`.

1. `Ideal.henselianRing_iff_le_jacobson_and_bijective_on_idempotents` -- combine the henselian
   pair criterion with absolute integral closedness of the relevant finite algebras.
2. `Ideal.henselianRing_iff_le_jacobson_and_surjective_on_idempotents` -- replace bijectivity by
   surjectivity using uniqueness of idempotent lifts modulo a Jacobson ideal.
