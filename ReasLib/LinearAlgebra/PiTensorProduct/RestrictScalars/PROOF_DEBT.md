# Indexed tensor-product restriction-of-scalars proof debt

This manifest lists every direct `sorry` in
`ReasLib.LinearAlgebra.PiTensorProduct.RestrictScalars`. The multilinear map and the induced
linear maps are explicit; only the following proposition-valued facts remain.

The structure-minimal `PiTensorProduct.RestrictScalars.map` API is derived
from these facts using the canonical type-alias action and introduces no
additional proof unit.

- `PiTensorProduct.restrictScalarsMap_tprod`: compute the induced map on a pure indexed tensor.
- `PiTensorProduct.restrictScalarsMap_surjective`: use pure-tensor induction and pointwise
  surjectivity for a nonempty index type.
