# Proof debt: fields are J-rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ0Ring.field` | Makes the canonical `J-0` property of fields available independently of stronger J conditions. |
| `IsJ1Ring.field` | Makes openness of the regular locus of a field directly inferable. |
| `IsJ2Ring.field` | Provides source clause 15.48.7 (1) as a universe-polymorphic canonical instance. |

Keeping all three instances is intentional: consumers may require exactly `J-0` or `J-1`, and
typeclass search should not have to derive those through an unrelated finite-type argument.  The
instances are proposition-valued and introduce no field model or point choice.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ0Ring.field` | `ReasLib/RingTheory/Regular/JRing/Field.lean` | Use that a field is nontrivial, Noetherian, and regular. |
| `IsJ1Ring.field` | `ReasLib/RingTheory/Regular/JRing/Field.lean` | Use that the whole one-point spectrum is the open regular locus. |
| `IsJ2Ring.field` | `ReasLib/RingTheory/Regular/JRing/Field.lean` | Apply the finite-type-domain/finite-algebra criteria over a field. |

