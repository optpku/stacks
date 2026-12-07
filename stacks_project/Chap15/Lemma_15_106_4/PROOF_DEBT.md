# API Rationale: Lemma 15.106.4

| Recalled API | Design reason |
|---|---|
| `Subalgebra.maximalWeaklyEtale.baseChangeAmbientMap` | The ambient tensor map is reusable independently of whether its image lands in the maximal weakly-etale subalgebra. |
| `Subalgebra.maximalWeaklyEtale.baseChangeMap` | The canonical codomain-restricted map is the actual comparison datum after base change. |
| `Subalgebra.maximalWeaklyEtale.baseChangeMap_apply` | The representative formula is the stable simplification rule for pure tensors. |
| `Subalgebra.maximalWeaklyEtale.baseChangeMap_bijective` | Bijectivity states the base-change theorem without defining a second equivalence or selecting an inverse. |

The ambient and restricted maps are separate because their codomains support different calculations.
The property theorem attaches to canonical data; callers needing an equivalence may derive it from
bijectivity without making that choice part of the owner.
