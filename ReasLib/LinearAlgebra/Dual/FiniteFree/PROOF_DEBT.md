# Duals of finite-free cokernels: API design and proof debt

This leaf owns the progressively specialized forms of Lemma 15.15.7 (`0EWY`).

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.range_dualAnnihilator_eq_bot_of_injective` | 5/5 | The dual annihilator of the range is the reusable submodule-level core and avoids constructing quotient representatives. | `:= sorry` |
| `LinearMap.quotient_range_dual_subsingleton_of_injective` | 5/5 | The canonical structural conclusion for a vanishing dual is `Subsingleton`; callers can install or eliminate it through ordinary typeclass APIs. | `:= sorry` |
| `LinearMap.quotient_range_dual_eq_zero_of_injective` | 5/5 | The elementwise zero theorem is the ergonomic consequence consumed by calculations without a local `Subsingleton` instance pin. | `:= sorry` |
| `LinearMap.quotient_range_dual_eq_zero_of_injective_fin` | 4/5 | This retains the source's standard coordinate presentation as a thin specialization of the arbitrary finite-free owner. | `:= sorry` |

`Module.Free` and `Module.Finite` are canonical structural assumptions and remain bracketed. The
endomorphism shape is mathematically essential: determinant/adjugate arguments compare a finite
free module with itself. The owner uses the canonical quotient by `LinearMap.range` and the
canonical `Module.Dual`; it introduces no chosen basis or dual equivalence.

## Exact proof-unit manifest

All four deferred declarations are in `ReasLib/LinearAlgebra/Dual/FiniteFree.lean` and have bodies
exactly `:= sorry`, in the same order as the API table. Prove the annihilator statement using a
finite basis and adjugate/determinant identities, identify the quotient dual with the annihilator,
then derive the elementwise and `Fin n` forms.

The chapter version before this API extraction contained complete proofs of the annihilator and
coordinate quotient-dual statements.  These four rows therefore record migration and
factorization debt: preserve that argument while separating the reusable annihilator,
subsingleton, elementwise, and coordinate interfaces.  They are not four independent gaps in the
source mathematics.
