# Unique factorization in regular local rings: proof debt

The deferred declaration is a canonical Prop-valued typeclass fact. It does not
select a parameter, factorization, prime generator, or localization datum.

## Exact proof-unit manifest

| Declaration | Canonical proof route | Proof body |
|---|---|---|
| `IsRegularLocalRing.uniqueFactorizationMonoid` | Induct on Krull dimension, choose a regular prime parameter, establish factoriality of the away localization from its lower-dimensional regular local stalks, and finish with Nagata's criterion and the height-one-prime characterization of UFDs. | `:= sorry` |
