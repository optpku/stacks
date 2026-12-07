# Proof debt: essential finite type extensions of J-2 rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ2Ring.of_finiteType` | Records the source's finite type stability as an explicit theorem.  The base ring is explicit because the target algebra alone does not determine it. |
| `IsJ2Ring.of_essFiniteType` | Exposes the more reusable localization-closed extension to essentially finite type algebras rather than forcing consumers to repeat finite-type-plus-localization arguments. |

The `J-2` base fact and finiteness facts are canonical typeclass inputs.  These theorems return
proposition-valued class evidence and install no local algebra or localization instances.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ2Ring.of_finiteType` | `ReasLib/RingTheory/Regular/JRing/EssentialFiniteness.lean` | Compose finite type algebras and apply the defining `IsJ2Ring.isJ1Ring_of_finiteType` property. |
| `IsJ2Ring.of_essFiniteType` | `ReasLib/RingTheory/Regular/JRing/EssentialFiniteness.lean` | Present the target as a localization of a finite type algebra and descend `J-2` through localization. |

