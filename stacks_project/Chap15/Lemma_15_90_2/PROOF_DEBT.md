# API Rationale: Lemma 15.90.2

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IdealPower.BaseChange.tensorUnit_bijective_iff_quotientByIdeal_bijective` | Recognition theorem reducing the torsion-category tensor unit to the quotient map modulo the ideal. |
| `ModuleCat.IdealPower.BaseChange.restricted` | Shared restricted extension functor whose unit is tested. |
| `RingHom.Flat.quotientByIdeal_pow_bijective` | Propagates quotient bijectivity from the ideal to all positive powers under flatness. |

The power theorem is exposed independently for reuse; the iff packages exactly the extra
faithfulness assumptions needed for categorical descent.
