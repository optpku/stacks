# Proof Debt: Monoidal Generation on Indiscrete Spaces

`Monoidal.lean` keeps the sectionwise bilinear maps, tensorator, inverse tensorator, tensor and
unit isomorphisms, and `Functor.CoreMonoidal` structure as explicit non-`Prop` data. The thirteen
deferred obligations below are exactly the proposition-valued naturality, inverse, and coherence
laws in that file; no carrier, map, operation, isomorphism, or instance is supplied by `sorry`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Indiscrete/Monoidal` | `bilinearMapOfTopApp_naturality` | Split an indiscrete open into the top and bottom cases, use the prescribed top component in the first case, and the unique zero restriction/component in the second. |
| `Indiscrete/Monoidal` | `bilinearMapOfTop_app_top` | Unfold `bilinearMapOfTopApp` at `op ⊤` and reduce the dependent `dite` transport to the identity. |
| `Indiscrete/Monoidal` | `tensorLiftPureTop_add_right` | Use additivity of `topValueIso.inv` and right-additivity of `RingedSite.tensorSection`. |
| `Indiscrete/Monoidal` | `tensorLiftPureTop_smul_right` | Compare the canonical scalar actions before and after forgetting commutativity, then use right-linearity of `RingedSite.tensorSection`. |
| `Indiscrete/Monoidal` | `tensorLiftRightTop_add` | Apply linear-map extensionality and left-additivity of `RingedSite.tensorSection` to the explicit right-linear maps. |
| `Indiscrete/Monoidal` | `tensorLiftRightTop_smul` | Apply linear-map extensionality and left-linearity of `RingedSite.tensorSection`, using the canonical scalar comparison. |
| `Indiscrete/Monoidal` | `tensorHom_tensorInv` | Use the bilinear universal-property computation on pure tensor sections and extensionality for module-sheaf tensor morphisms to show that the explicit forward tensorator followed by `homOfTop` is the identity. |
| `Indiscrete/Monoidal` | `tensorInv_tensorHom` | Evaluate the composite on the top open, use `homOfTop` extensionality and `topValueIso`, and reduce the module tensor map to the identity by `TensorProduct` extensionality. |
| `Indiscrete/Monoidal` | `tensorIso_inv_natural_left` | Reduce both morphisms to their top-open components and prove functoriality of the explicit inverse tensorator in the left module variable on pure tensors. |
| `Indiscrete/Monoidal` | `tensorIso_inv_natural_right` | Reduce both morphisms to their top-open components and prove functoriality of the explicit inverse tensorator in the right module variable on pure tensors. |
| `Indiscrete/Monoidal` | `tensorIso_inv_associativity` | Reduce to the top open and compare both composites on triple pure tensors, using associativity of module tensor products and `RingedSite.tensorSection_assoc`. |
| `Indiscrete/Monoidal` | `tensorIso_inv_left_unitality` | Reduce to the top open and identify the explicit structure-module comparison with the left unitor through `unitTensorIso` and `topValueIso`. |
| `Indiscrete/Monoidal` | `tensorIso_inv_right_unitality` | Reduce to the top open and identify the explicit structure-module comparison with the right unitor through `unitTensorIso` and `topValueIso`. |

Imported tensor-sheaf and indiscrete-equivalence infrastructure may contribute its separately
tracked proof debt to axiom audits. This file records only the thirteen `:= sorry` obligations owned
directly by `Indiscrete/Monoidal.lean`.
