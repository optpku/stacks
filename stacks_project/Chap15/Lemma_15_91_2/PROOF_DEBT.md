# API Rationale: Lemma 15.91.2

| Recalled API | Design reason |
|---|---|
| `tensorProduct_prod_nontrivial_of_principalPowerQuotientMap_bijective` | This is the reusable tensor-faithfulness criterion for an arbitrary compatible base-change map. The quotient bijectivity family stays an explicit hypothesis because it is noncanonical evidence attached to `phi` and `f`. |
| `tensorProduct_principalAdicCompletion_prod_nontrivial` | This convenience view specializes the generic criterion to the canonical completion, whose quotient comparison is already available from the completion owner. |

`Nontrivial M` is a typeclass because the conclusion reflects a structural property of the module.
The displayed `let _ : Algebra R R' := phi.toAlgebra` is confined to the recalled theorem's type:
an arbitrary `RingHom` determines the scalar action, while the facade does not install a competing
ambient algebra instance. `TensorProduct` scope is opened only to display the canonical type.
