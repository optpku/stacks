# Pushforward architecture

Pushforward is a localization construction with a fibred action on top.  The layers are kept
visible because the source localization, cartesian map, Hom action, and pseudofunctorial coherence
have different hypotheses and different reuse patterns.

## Four ownership layers

1. `Functor.pushforwardSource`, `Functor.pushforwardFractions`, and `Functor.pushforward` own the
   prelocalized category, denominator property, and localization category.  Their projection
   owners are separate: `Functor.Pushforward.sourceProjection`,
   `Functor.Pushforward.projection`, and `Functor.pushforwardProjection`.
2. The `Pushforward/Map` leaves (namespace `Functor.Pushforward`) own the map induced by a
   cartesian based functor and its object/map formulas.  `Map/Fibered` adds the endpoint
   certification; it does not replace the neutral map owner.
3. The `Pushforward/Hom` leaves own the pushforward-pullback comparison.  `Hom/Precompose` is the
   based layer, `Hom/Cartesian` is the universe-polymorphic cartesian layer, and `Hom/Fibered`
   is the fixed `FiberedCategoryOver` specialization.
4. `Pushforward.Pseudofunctor` and `Equivalence` own identity/composition and equivalence
   transport, while their computation leaves remain independently importable.

This order means a statement about fractions does not accidentally acquire a stack or a fixed
universe assumption.  Conversely, a stack consumer can import the bundled specialization without
reconstructing the localization boundary.

## Why choices are explicit

`ProjectionChoice`, `MapInversionChoice`, and `InversionChoice` are Prop-valued certification
owners.  They record that the prelocalized projection or map inverts the relevant fractions (and,
at bundled layers, that the induced projection is fibred); they do not store a second selected
functor.  The actual projection and map data are the explicit localization lifts `projection` and
`map`, parameterized by those proofs.  Quasi-inverses used later in Hom equivalences are separate
Type-valued data owners.

There is no globally preferred proof presentation in the general setting.  The `canonical`
theorems supply ordinary proof defaults, while explicit choice arguments keep proof debt out of
the concrete localization data and permit proof-independence comparisons.  Consumers should use
the projection/map specifications rather than inspect either the proof owner or the localization
construction.

The proof of cartesianness is a proposition field.  It may be deferred at statement stage, while
the source category, fractions, maps, and projections remain concrete data.  This separation keeps
the data owner auditable under `#print axioms` and avoids making downstream computations depend on
proof irrelevance or a particular witness package.

## Assumption discipline

Finite-limit and pullback assumptions recur in the map and Hom leaves because each construction
uses a specific universal property.  They are not bundled into a stronger global class merely to
make a header shorter.  A repeated assumption is acceptable when it documents the actual boundary;
the API should instead gain a new shared instance only when the same canonical construction is
repeated and typeclass search cannot find it.

`map`, `map.ofInversionChoice`, and the `Map/TwoCell` maps expose the minimal cartesian input at
the functor and `2`-cell levels.  Convenience bridges may package a proof family with endpoint
projection proofs, but the raw owner remains available for users who already have those
certificates.

## Consumer rule

Import `Pushforward/Map` for object/map computations, `Pushforward/Hom/Cartesian` for the neutral
Hom action, and the pseudofunctor leaves only when coherence is needed.  A proof that unfolds a
localization quotient or rebuilds a `letI` for its projections is using the wrong layer.

The map-specific owner chain and its proof/data boundary are documented in
[`Map/ARCHITECTURE.md`](Pushforward/Map/ARCHITECTURE.md).
