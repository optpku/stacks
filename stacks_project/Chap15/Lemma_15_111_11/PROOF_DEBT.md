# API Rationale: Lemma 15.111.11

| Recalled API | Design reason |
|---|---|
| `typed specialization of integralClosure.Tower.decompositionHom_surjective` | The source check states surjectivity of decomposition groups along the explicit Galois tower. |
| `typed specialization of integralClosure.Tower.inertiaHom_surjective` | The inertia-group companion records the corresponding atomic surjectivity result. |
| `integralClosure.Tower.towerMap` | The canonical map between integral closures is explicit data avoiding a pair-dependent algebra instance. |
| `integralClosure.Tower.under` | Contraction along `towerMap` gives the intermediate prime used by both group maps. |
| `integralClosure.Tower.decompositionHom` | The homomorphism between decomposition groups is the concrete map whose surjectivity is asserted. |
| `integralClosure.Tower.decompositionHom_surjective` | Surjectivity remains an independent property of the canonical group homomorphism. |
| `integralClosure.Tower.inertiaHom` | The inertia subgroup homomorphism is exposed separately from the decomposition map. |
| `integralClosure.Tower.inertiaHom_surjective` | Its surjectivity is atomic and does not select lifts. |
| `integralClosure.Tower.map_stabilizer_eq` | The subgroup-image equality is the set-level companion for decomposition groups. |
| `integralClosure.Tower.map_inertia_eq` | The corresponding inertia image equality supports subgroup calculations. |

Explicit contraction through `towerMap` avoids globally installing an algebra structure that depends
on the chosen tower.  Concrete homomorphisms, surjectivity, and subgroup-image equations remain
separate layers for map-, element-, and subgroup-level consumers.
