# Proof debt: Frobenius finite-extension intersection

Only the finite-dimensional descent remains deferred in this leaf; the generic compositum API is
owned by `Frobenius.Compositum`.

## API design

| Declaration | API reason |
|---|---|
| `FieldExtension.Frobenius.subfield_eq_iInf_compositumMap` | Uses the lattice of `Subfield`s as the canonical core: infima, maps, and composita are represented without introducing chapter-local intermediate-field data.  This is the reusable statement for finite extensions. |
| `FieldExtension.Frobenius.subfield_eq_iInf_compositum_toSubfield` | Preserves the source's `IntermediateField` presentation as a thin representation bridge.  It is useful for existing consumers but does not duplicate the finite-dimensional descent argument. |

`FiniteDimensional K L` is the precise extension hypothesis used by coefficient descent.  The
family equality and directedness remain explicit propositions because they describe the supplied
family.  There is intentionally no `Nonempty A` assumption: the empty-family case is mathematically
part of the source statement, and adding such a parameter would weaken the API.  No basis or finite
generating set is selected publicly.

## Proof-unit manifest

| Declaration | File | Remaining obligation | Canonical route |
|---|---|---|---|
| `FieldExtension.Frobenius.subfield_eq_iInf_compositumMap` | `ReasLib/FieldTheory/Frobenius/FiniteExtension.lean` | Rebuild the finite-dimensional coefficient-descent argument and compare each scalar extension with `Subfield.map`. | `Subfield.map_sup`, finite-dimensional Frobenius tower API, and the directed-intersection owner |
| `FieldExtension.Frobenius.subfield_eq_iInf_compositum_toSubfield` | `ReasLib/FieldTheory/Frobenius/FiniteExtension.lean` | Transport the canonical lattice theorem through the representation bridge. | `compositum_toSubfield_eq_compositumMap` |

The former Chapter 15 clause (1) proof was not mechanically portable: it depended on the
chapter-local p-basis differential criterion and coordinate descent.  The new Kähler owner keeps
the source statement and records that proof as deferred until those prerequisites have canonical
ReasLib owners.  The finite-extension proof must also split on `isEmpty_or_nonempty A`: the empty
family case is part of the source-faithful statement and should be discharged from the resulting
perfectness of `K` and `L`, rather than by adding a spurious `Nonempty A` parameter.
