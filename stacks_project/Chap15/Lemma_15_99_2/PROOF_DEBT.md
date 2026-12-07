# API Rationale: Lemma 15.99.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf` | Recalling the same canonical comparison prevents the truncation theorem from silently selecting a second morphism with equivalent endpoints. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf_isIso_of_finiteInjectiveDimension_of_finiteTorDimension_of_truncLE_isPseudoCoherent` | The long name intentionally exposes every independent hypothesis: finite injective dimension on both objects, finite Tor dimension of `RHom`, and pseudo-coherence of every lower truncation. |

This is a criterion for an existing map, not a new construction.  The universal quantifier over
truncation degrees stays in the public statement because replacing it with a bundled auxiliary
predicate would obscure the exact mathematical input without reducing proof obligations.  The
closed structure and tensor model remain explicit data so the theorem can be used with noncanonical
models.
