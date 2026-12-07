# API Rationale: Lemma 15.106.3

| Recalled API | Design reason |
|---|---|
| `Subalgebra.maximalWeaklyEtale.map` | An algebra homomorphism restricts canonically to a map between maximal weakly-etale subalgebras. |
| `Subalgebra.maximalWeaklyEtale.functor` | Bundling those maps as a functor owns identity and composition coherence. |
| `Subalgebra.maximalWeaklyEtale.comap_of_injective` | Under injectivity, the source maximal subalgebra is identified with the appropriate comap, preserving the precise subobject statement. |
| `Subalgebra.maximalWeaklyEtale.preservesFilteredColimits` | The functor-level theorem records compatibility with filtered colimits independently of a chosen diagram presentation. |
| `Subalgebra.maximalWeaklyEtale.eq_sSup_of_directed` | The directed-supremum formula is the order-theoretic computational core of filtered-colimit preservation. |
| `Subalgebra.maximalWeaklyEtale.reductionMap` | Passing to the reduction has a canonical concrete map on maximal weakly-etale subalgebras. |
| `Subalgebra.maximalWeaklyEtale.reductionMap_bijective` | Bijectivity is separate from the map data so injectivity and surjectivity can be used independently. |
| `Subalgebra.maximalWeaklyEtale.pi` | Finite products commute with the construction through a canonical algebra equivalence. |
| `Subalgebra.maximalWeaklyEtale.isField_of_idempotents` | Trivial ambient idempotents imply the maximal subalgebra is a field, isolating the connectedness argument. |
| `Subalgebra.maximalWeaklyEtale.isSeparable_of_idempotents` | Separability of that field is available as its own canonical property. |
| `Subalgebra.maximalWeaklyEtale.isAlgebraic_of_idempotents` | Algebraicity remains atomic because it is consumed independently of separability. |

Concrete maps precede property theorems; the functor centralizes coherence, while map-level APIs
support calculations.  Reduction bijectivity and product compatibility do not replace the maps or
equivalences they describe.  Field, separability, and algebraicity stay separate canonical classes.
