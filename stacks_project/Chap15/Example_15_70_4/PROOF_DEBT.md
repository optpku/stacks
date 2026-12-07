# Example 15.70.4 integration

The natural-number-indexed chain complex is the canonical one-sided model of the source's
nonpositive cohomological resolution. A bi-infinite periodic complex would be acyclic and would not
represent the residue module.

| Recalled API | Design reason |
|---|---|
| `inferInstance : QuasiIso (DualNumber.Periodic.augmentation k)` | The typed source check consumes resolution correctness as a canonical instance, avoiding proof-local reconstruction of the quasi-isomorphism. |
| `inferInstance : Injective ((DualNumber.Periodic.complex k).X n)` | Term injectivity is likewise consumed by inference at each natural degree, exactly matching the source representative. |
| `DualNumber.Periodic.complex` | The explicit chain data is owned by the generic alternating-constant construction and is shared by every later map and instance. |
| `DualNumber.Periodic.augmentation` | The chain map uses the canonical residue quotient at degree zero and is reusable independently of its quasi-isomorphism proof. |
| `DualNumber.Periodic.augmentation_f_zero` | A stable degree-zero computation theorem lets consumers reason about the quotient component without unfolding the chain map. |
| `DualNumber.regularInjective` | Algebraic self-injectivity of the regular dual-number module over a field is the reusable input behind all term instances. |
| `DualNumber.Periodic.termInjective` | The named instance owner propagates regular injectivity to every term; exposing it separately audits the inference path used by the typed check. |

Concrete-data and proof-law audits remain in the dual-number owner debt document.
