# Indexed-functor descent transport

This directory is the reusable transport layer for descent data attached to a pseudofunctor
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`.  It is intentionally below the family/overlap presentation and does
not select pullbacks or a covering topology.

## Owner graph

```text
Mathlib `Pseudofunctor.DescentData`
  -> `IndexedFunctor.mapDescentData` (object/map transport)
  -> `mapDescentData.functor` (modification action)
  -> `Canonical.Comparison` / `PullFunctor`
  -> `FullyFaithful` / `Properties`
```

`DescentData/Basic.lean` owns the concrete object and morphism transport.  The nested
`Object.Hom`, `Object`, and `Map` namespaces mirror the fields of Mathlib's descent datum and keep
the data owner separate from its computation lemmas.  `Functoriality.lean` adds only the action on
indexed-functor modifications.  `Canonical.lean` and `PullFunctor.lean` are comparison layers; they
do not redefine canonical descent data.  `FullyFaithful.lean` and `Properties.lean` add predicates
that genuinely require fiberwise hypotheses.

## Why the explicit-proof bridge has `letI`

`mapDescentData.homEquiv` is the canonical API for clients that already have an ambient
`[H.FiberwiseFullyFaithful]` instance.  Some consumers instead carry an ordinary proposition
`hH : H.FiberwiseFullyFaithful` as theorem data.  `homEquivOf` is a named bridge for that use case:
it installs `hH` only while elaborating the canonical construction and returns the same equivalence.
The local instance is therefore temporary data registration, not a rebuilt fiberwise structure;
making it global would pollute typeclass search and could create loops.  Downstream code should use
`homEquivOf` rather than repeat this registration block.

## Generality and parameter policy

The transport is over `𝟭 C`, so no artificial base-change equivalence is assumed.  The indexing
family `X` and displayed maps `f` are explicit because they are semantic input to a descent datum;
category instances and the pseudofunctors are implicit wherever inference can recover them.  The
API does not assume global pullbacks or a topology.  Those assumptions belong to the family pullback
and stack-property layers that consume this transport.

## Import route and review rule

Import `DescentData.Basic` for object/map formulas, `Functoriality` for modification transport,
`Canonical` or `PullFunctor` for comparison isomorphisms, and `Properties` only when a prestack or
stack predicate is needed.  Aggregates preserve convenient import paths.  Before adding a new
statement, check whether it is a projection of `mapDescentData`, a comparison of two existing
presentations, or a genuinely new fiberwise property; only the last case may introduce a new owner.
