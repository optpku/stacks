# Lemma 15.6.2 API

This leaf presents the spectrum of a surjective ring pullback as a topological pushout.  The
topological space and four arrows are transparent `PrimeSpectrum.comap` data; commutativity and
the pushout universal property are the two proposition-valued proof units.

## API design reasons

| Declaration | Kind | Design reason |
| --- | --- | --- |
| `SurjectiveRingPullbackSituation.specBprime` | topological object | Names `TopCat.of (PrimeSpectrum S.Bprime)` so every arrow in the square has one definitionally identical target.  It remains an abbreviation of the standard spectrum owner. |
| `SurjectiveRingPullbackSituation.specToB` | spectrum morphism | Bundles `PrimeSpectrum.comap S.toA` with its canonical continuity proof, fixing the contravariant direction `Spec(A) -> Spec(B)`. |
| `SurjectiveRingPullbackSituation.specToAprime` | spectrum morphism | Performs the analogous contravariant construction for `S.fromAprime`; keeping it separate makes the span forming the pushout explicit. |
| `SurjectiveRingPullbackSituation.specBToBprime` | spectrum morphism | Uses the first pullback projection `B' -> B`, hence produces the cocone leg `Spec(B) -> Spec(B')` without asking inference to choose a ring map. |
| `SurjectiveRingPullbackSituation.specAprimeToBprime` | spectrum morphism | Uses the second pullback projection `B' -> A'`, providing the other cocone leg with the same explicit target. |
| `SurjectiveRingPullbackSituation.spec_square_commutes` | square law | Isolates equality of the two composites as a proposition so the four concrete arrows remain independently reusable. |
| `spec_pullback_of_surjective_isPushout` | source-facing universal property | States the result using the standard `CategoryTheory.Limits.IsPushout` predicate on the named square, avoiding a second pushout object or chosen colimit cocone. |

Surjectivity is carried by `SurjectiveRingPullbackSituation`; it is not repeated as a separate
hypothesis on `S.toA`.  The only ambient assumptions are commutative rings, exactly those needed by
`PrimeSpectrum` and the pullback situation.  No local instance or notation is introduced, and the
four ring maps remain explicit projections of `S` to avoid direction or algebra-map ambiguity.

`Mathlib.Topology.Category.TopCat.Basic` and
`Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs` are direct public imports because
`TopCat` morphisms and `IsPushout` occur in the public declaration types.  Naming those dependencies
prevents this leaf from relying on accidental transitive imports of its ReasLib owners.

## Proof-unit manifest

The following declarations in `stacks_project/Chap15/Lemma_15_6_2.lean` have body exactly
`:= sorry`:

- `SurjectiveRingPullbackSituation.spec_square_commutes`;
- `spec_pullback_of_surjective_isPushout`.

The spectrum object and all four morphisms are explicit abbreviations.

## Concrete-data axiom audit

`#print axioms` covers the spectrum object and all four arrows.  Private-overlay compilation reports
the same set for each declaration:

```text
[propext, Classical.choice, Quot.sound]
```

In particular, none of these concrete declarations depends on `sorryAx`; the only staged proof
debt is confined to the two proposition-valued declarations listed above.
