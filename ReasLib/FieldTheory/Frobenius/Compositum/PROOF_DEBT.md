# Proof debt: Frobenius composita

The compositum is deterministic; the elementary inclusions and representation bridge are the
remaining proposition-valued units in this leaf.

| declaration | remaining obligation | canonical route |
|---|---|---|
| `FieldExtension.Frobenius.subfield_le_compositum` | Show that every Frobenius generator belongs to the `IntermediateField.adjoin`. | `IntermediateField.subset_adjoin` |
| `FieldExtension.Frobenius.compositum_toSubfield_eq_compositumMap` | Compare `IntermediateField.adjoin` with the subfield supremum and identify the subtype image. | `IntermediateField.adjoin_toSubfield`, `Subfield.map`, and extensionality |
| `FieldExtension.Frobenius.subfield_le_compositumMap` | Unfold the scalar-extended compositum and apply the left-summand lattice inclusion. | `le_sup_left` |
| `FieldExtension.Frobenius.compositumMap_map_eq` | Compare the two scalar-extension maps in a tower and absorb the intermediate Frobenius summand. | `Subfield.map_sup`, `Subfield.map_map`, and `map_pow` |
| `FieldExtension.Frobenius.compositum.isPurelyInseparable` | Show that every element of `K` has its p-th power in the compositum, so `K` is exponent-one purely inseparable over that compositum. | `isPurelyInseparable_iff_pow_mem`, `IntermediateField.subset_adjoin` |
| `FieldExtension.Frobenius.isPurelyInseparable_of_subfield_le` | Transport the p-th-power containment criterion from `K` to an arbitrary intermediate base field. | `isPurelyInseparable_iff_pow_mem`, the supplied subfield inclusion |

The owner is independent of p-bases and Chapter 15.  The PBasis owner imports this leaf directly;
chapter facades keep the older `compositum` spelling only as a compatibility view.

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.Frobenius.compositum` | Places the base image and Frobenius subfield in one canonical `IntermediateField`, independent of p-basis terminology. |
| `FieldExtension.Frobenius.compositum.isPurelyInseparable` | Makes the structural exponent-one extension available by typeclass search. |
| `FieldExtension.Frobenius.isPurelyInseparable_of_subfield_le` | Generalizes the instance to any intermediate field containing all p-th powers. |
| `FieldExtension.Frobenius.compositumMap` | Gives scalar extension directly in the `Subfield` lattice used by directed intersections. |
| `FieldExtension.Frobenius.subfield_le_compositum` | Exposes the left summand inclusion without unfolding the adjoin. |
| `FieldExtension.Frobenius.subfield_le_compositumMap` | Provides the corresponding scalar-extended inclusion. |
| `FieldExtension.Frobenius.compositum_toSubfield_eq_compositumMap` | Isolates the `IntermediateField`/`Subfield` representation bridge. |
| `FieldExtension.Frobenius.compositumMap_map_eq` | States the scalar-tower absorption law needed by finite-extension descent. |

`compositum` and `compositumMap` are explicit data and have no `sorryAx`.
The remaining six declarations in
`ReasLib/FieldTheory/Frobenius/Compositum.lean` have bodies exactly `:= sorry`.
