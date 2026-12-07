# Pro-Object API Layout

The pro-object support is organized by mathematical owner rather than by a
Stacks chapter or a particular inverse-system presentation.

```text
Basic
  ├─ Constant
  └─ HomColimit
       └─ Representative
            └─ Value

Sequential/Basic
  ├─ Sequential/Functoriality
  └─ Sequential/Realization
       └─ Sequential/CommonRefinement
            ├─ Sequential/CommonRefinement/Functoriality
            ├─ Sequential/Quotient
            │    └─ Sequential/Quotient/{Functoriality,NatTrans}
            ├─ Sequential/Distinguished
            └─ Sequential/DerivedLimit

Sequential/Shift              (Functoriality + Realization)
  └─ Sequential/Isomorphism   (CommonRefinement/Functoriality)
```

`Pro.IsConstant P X` is the presentation-independent statement that a pro-object
`P` is constant with value `X`. `Pro.HasValue F X` is its Hom-colimit formulation
for a presentation. Import `Pro/Representative` to pass between those forms or to
construct and inspect a stage representative; import `Pro/Value` for
essential-constancy and postcomposition APIs.

`Pro.SequentialHom` is the concrete monotone representative of a morphism
between `ℕᵒᵖ` presentations. `Sequential/Basic` owns its explicit data,
`Sequential/Realization` owns the canonical mathematical morphism `r.toHom`,
and `Sequential/CommonRefinement` owns equality and the quotient comparison.
Use `IsIso r.toHom` for pro-isomorphisms. `HasRepresentativeInverse` is the
separate refinement-level criterion for consumers that need eventual stage
factorizations. `isIso_toHom_map` and `isIso_toHom_whiskerRight` are the
canonical stagewise-functorial transport APIs for that invertibility.

`Sequential/Interleaving` owns two constructive sources of representative
inverses. `Pro.SequentialFactorization X Y` records factorizations
`X(k(i + 1)) ⟶ Y(i) ⟶ X(k i)` and constructs the transitions of `Y`, the two
natural transformations, and the two `SequentialHom` representatives. It is
the reusable shape behind Koszul--Tate towers. `Pro.SequentialInterleaving`
is the stronger alternating presentation in which both systems are sampled
along one common strictly increasing reindexing; clients should not impose
that stronger indexing merely to prove a pro-isomorphism.

The derived-category statements import `DerivedCategory/Pro/Sequential`; they
depend only on the leaves above and the canonical t-structure bounded-diagram
API, never on `stacks_project/Chap13`.
