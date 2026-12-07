# Auto-associated rings: API design and proof debt

This leaf owns Definition 15.15.1 (`05GM`) at the associated-prime layer.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsAutoAssociatedRing` | 5/5 | The source notion is genuinely canonical ambient structure: a local ring whose maximal ideal is weakly associated to the regular module. A Prop class lets local-ring and associated-prime consumers infer the fact without duplicating ring data. | Prop class with source fields |
| `isAutoAssociatedRing_iff` | 5/5 | In an already local context, weak association is the only remaining condition. The iff is the constructor/eliminator interface and avoids direct structure assembly in proofs. | `:= sorry` |
| `IsAutoAssociatedRing.exists_torsionOf_isIdealOfDefinition` | 5/5 | This extracts the exact elementwise witness used by annihilator arguments. The element is genuine existential output and is not installed as a typeclass or selected globally. | `:= sorry` |
| `IsAutoAssociatedRing.of_field` | 4/5 | A field is the canonical base case: its maximal ideal is bottom and is weakly associated via a nonzero regular element. Naming the instance makes the fact auditable and directly referenceable while retaining automatic synthesis. | `:= sorry` Prop-valued instance |

`IsLocalRing R` is inherited by the class because locality is part of the definition, not an
extra theorem hypothesis. The weak-association field uses the existing
`Ideal.IsWeaklyAssociatedToModule` owner and the canonical `maximalIdeal R`; no parallel prime or
annihilator notion is introduced. The existential torsion witness remains explicit output because
there is no canonical element to choose.

## Exact proof-unit manifest

All deferred declarations are in
`ReasLib/RingTheory/Ideal/AssociatedPrime/AutoAssociated.lean` and have bodies exactly `:= sorry`.

1. `isAutoAssociatedRing_iff` -- construct/project the weak-association field in a local ring.
2. `IsAutoAssociatedRing.exists_torsionOf_isIdealOfDefinition` -- choose a weak-association
   torsion witness and identify its radical with the maximal ideal.
3. `IsAutoAssociatedRing.of_field` -- prove bottom is weakly associated to the regular module of a
   field.

All three proofs were complete in the chapter file before this owner extraction.  The rows above
record migration debt only: the proofs should be moved without changing the class fields, the
existential witness, or the named field instance.
