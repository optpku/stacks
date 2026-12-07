# Inverse-image comparison architecture

The comparison directory is a routing layer for one mathematical Hom equivalence, not a family of
competing inverse-image definitions.  All routes compare a source morphism category with the
category obtained by postcomposing with the chosen stackification comparison.

## Choose the smallest route

| Existing input | Owner | What it exposes |
| --- | --- | --- |
| Only the heterogeneous inverse-image objects | `Cartesian.pointwiseMapHom` | canonical choice via `Functor.asQuasiInverse` |
| A specified quasi-inverse of the heterogeneous pushforward Hom functor | `Cartesian.mapHom` | object/map formulas and comparison isomorphism |
| A fixed-owner pushforward inversion family and a stackification lift | `mapHom` | direct stack-morphism action and its choice independence |
| A quasi-inverse of the canonical forward `homFunctor` | `mapHom.ofHomQuasiInverse` | alternate lift-functor presentation |

The first route is ergonomic for ordinary consumers.  The second keeps noncanonical data visible
for coherence or universe-sensitive arguments.  The third is the source-facing fixed-owner route;
its Prop-valued inversion certificate and Type-valued quasi-inverse are separate inputs.  The
fourth starts from the already assembled Hom equivalence and is useful when the forward functor is
the object already present in a proof.

## Comparison and choice laws

Each route owns its `obj`/`map` computations and comparison isomorphism.  `Choice` and
`Presentation` leaves prove that changing a quasi-inverse or presentation changes the result only
by a canonical natural isomorphism.  These are coherence APIs, not extra choices.  The global
`PseudofunctorChoice` and `CoherentPseudofunctorChoice` live one level up and assemble all object
and Hom choices only when a pseudofunctor is required.

Import `Comparison` only for a broad source recall.  A downstream proof should import one of the
four owner leaves above, which keeps assumptions and proof debt at the smallest mathematical
boundary.
