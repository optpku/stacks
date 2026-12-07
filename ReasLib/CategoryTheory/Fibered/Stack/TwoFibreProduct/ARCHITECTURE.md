# Two-fibre products of stacks

Two-fibre products are owned by the generic bicategorical construction and then lifted through
the relevant full subbicategory.  The stack-in-groupoids route is representative:

```text
CategoryTheory.TwoFibreProduct
  -> FiberedCategoryOver.Groupoids
  -> StackOver.Groupoids (stack closure)
  -> projections/comparison/cone/bilimit
```

The `ambient`, `apex`, `fst`, `snd`, and `comparisonIso` declarations are explicit data bridges;
their `toGroupoids`/`.hom` readouts make the relation to the neutral owner usable without unfolding
`ObjectProperty.FullSubbicategory.mk`.  Only `isStackOnSite` and the bilimit instance are
proposition-valued closure facts.  This keeps the carrier and projection choices deterministic and
prevents an artificial categorical isomorphism claim: the universal property is a bicategorical
bilimit, hence unique only up to equivalence.

The `Pseudofunctor` leaves package the same construction on cospans.  `Action`, `Comparison`, and
`Projections/Computations` are separate so a consumer needing only one component does not import
the whole pseudofunctor.  The source-facing Chap08 labels use `02ZL`; the generic owner remains
available independently of stack or groupoid hypotheses.

## Review rule

If a proposed theorem mentions no stack/groupoid predicate, move it to the generic
`Bicategory.Limits.PseudoPullback` or `Fibered/TwoFibreProduct` layer.  If it only projects a
full-subbicategory field, add a computation lemma here instead of introducing a wrapper object.
