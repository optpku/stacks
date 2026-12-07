# API Rationale: Lemma 15.105.17

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.residueField_isAlgebraic` | The algebraicity conclusion is exposed atomically for every lying-over prime pair. |
| `Algebra.WeaklyEtale.residueField_isSeparable` | Separability is a distinct, commonly consumed property and should not require destructing a conjunction. |
| `Ideal.ResidueField.algebraOfLiesOver` | The canonical induced residue-field algebra structure is owned separately from the two property theorems. |

The algebra structure is inferable from the packaged lying-over data and is therefore canonical.
Algebraicity and separability remain separate propositions because downstream uses generally need
only one.  Fiber-prime constructions and finite-stage proof machinery stay private to the owner.
