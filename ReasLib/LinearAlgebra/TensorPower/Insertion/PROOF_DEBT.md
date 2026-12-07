# Tensor-power insertion API

## Owner layout

- `Slots.lean` owns the ordered slot pair, degree normalization, insertion and
  deletion, and their multilinear and linear forms.
- `Exterior.lean` owns repeated-entry relations, family presentation maps, and
  the intrinsic exterior-power kernel presentation.
- `Symmetric.lean` owns commutator relations and the symmetric-power
  presentation.
- `../Insertion.lean` is an import aggregate and contains no declaration.

The exterior and symmetric layers use separate subnamespaces, so declarations
such as `relationMap` and `generator_exact_sequence` remain short without
losing their mathematical owner.  Consumers needing only exterior relations do
not import the subtraction-bearing symmetric layer.

The data definitions are explicit.  Their `let` bindings name deterministic
reindexing maps, expected tensor degrees, or the two canonical `Finsupp.lsum`
summands; none selects a witness or installs a local instance.  No concrete
data declaration below depends on `sorryAx`.

The symmetric kernel statements currently take `R : Type` (universe zero).
Mathlib's `SymmetricPower.mk R (Fin n) M` requires the coefficient ring and
the standard index type in the same universe.  The relation-map data itself
remains universe-polymorphic; this is a library universe constraint rather
than a mathematical restriction added by this API.

The former global chapter aliases and their proof-only quotient helpers had no
consumer after Chap10 10.13.4 migrated to these owners.  They are classified as
`remove`, rather than retained as duplicate compatibility APIs.  The Chap10
10.13.3 facade directly checks the two canonical exact-sequence theorems.

## Proof-unit manifest

Each entry below is one independently schedulable declaration whose body is
exactly `:= sorry`.

Owner file `ReasLib/LinearAlgebra/TensorPower/Insertion/Slots.lean`:

- `TensorPower.Insertion.insert_delete`
- `TensorPower.Insertion.insert_apply_left`
- `TensorPower.Insertion.insert_apply_right`
- `TensorPower.Insertion.delete_insert`
- `TensorPower.Insertion.rightSlot_eq_left_succAbove_predAbove`
- `TensorPower.Insertion.twoSlotMapAux_tprod`
- `TensorPower.Insertion.twoSlotMap_tprod`

Owner file `ReasLib/LinearAlgebra/TensorPower/Insertion/Exterior.lean`:

- `TensorPower.Insertion.Exterior.ker_eq_span_repeatSet`
- `TensorPower.Insertion.Exterior.generator_ker_eq_range`
- `TensorPower.Insertion.Exterior.generator_exact`
- `TensorPower.Insertion.Exterior.generator_surjective`
- `TensorPower.Insertion.Exterior.generator_exact_sequence`

Owner file `ReasLib/LinearAlgebra/TensorPower/Insertion/Symmetric.lean`:

- `TensorPower.Insertion.Symmetric.generator_ker_eq_range`
- `TensorPower.Insertion.Symmetric.generator_exact`
- `TensorPower.Insertion.Symmetric.generator_surjective`
- `TensorPower.Insertion.Symmetric.generator_exact_sequence`

The aggregate and the Chap10 10.13.3/10.13.4 facades contain no proof unit.
