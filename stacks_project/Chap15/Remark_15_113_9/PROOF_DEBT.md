# API Rationale: Remark 15.113.9

| Recalled API | Design reason |
|---|---|
| `FixedPoints.subalgebraAlgebraOfLe` | A subgroup inclusion canonically induces the algebra structure between fixed subalgebras; naming it avoids locally inventing scalar towers. |
| `IntermediateField.fixedFieldQuotientHom_bijective` | The Galois correspondence is exposed as bijectivity of the quotient restriction map, giving a canonical group identification without choosing an inverse. |
| `integralClosure.FixedPoints.isIntegralClosure` | Fixed subalgebras are identified with integral closures in fixed fields so standard integral-closure ramification APIs remain available at every tower level. |
| `integralClosure.FixedPoints.etaleAt_inertia` | The inertia fixed subalgebra is etale at the contracted prime, packaging the local unramified step of the tower. |
| `Ideal.ResidueField.Invariant.Decomposition.residueHom_bijective` | The decomposition quotient acts as the full residue-field Galois group; bijectivity states this without selecting automorphism lifts. |
| `Ideal.inertiaSubgroup_normal` | Normality of inertia in the decomposition group justifies both the quotient group and its fixed-field extension. |
| `Ideal.tameInertia` | The tame quotient is canonical ideal-level data and should not be recreated from the local aliases `I` and `P`. |
| `Ideal.ramificationIdx` | Ramification indices remain attached to ideals and algebra maps, keeping the numerical API independent of fixed-field notation. |
| `under_liesOver_maximalIdeal (D)` | The contraction to the decomposition fixed subalgebra lies over the base maximal ideal, supplying the canonical residue-field map at this level. |
| `under_liesOver_maximalIdeal (P)` | The corresponding wild-fixed contraction lies over the base branch and supports the base-to-wild comparison. |
| `fixedField_isGalois_of_normal (I <= D)` | Normality of inertia gives the Galois extension from the decomposition fixed field to the inertia fixed field. |
| `fixedFieldQuotientHom_bijective (I <= D)` | Restriction identifies `D / I` with the Galois group of the first fixed-field step. |
| `fixedField_isGalois_of_normal (P <= I)` | Normality of wild inertia gives the tame fixed-field step as a Galois extension. |
| `fixedFieldQuotientHom_bijective (P <= I)` | Restriction identifies tame inertia `I / P` with the Galois group of the tame fixed-field step. |
| `fixedField_isGalois_of_normal (P <= D)` | Normality through the full decomposition group gives the composite wild-fixed extension as Galois. |
| `fixedFieldQuotientHom_bijective (P <= D)` | The quotient `D / P` is canonically identified with the Galois group of the composite fixed-field step. |
| `primesOver_under_eq_singleton_of_le (mI over mD)` | Prime uniqueness between the decomposition and inertia fixed rings is stated as a singleton fiber, avoiding a chosen unique-prime witness. |
| `primesOver_under_eq_singleton_of_le (mP over mI)` | The same singleton formulation records uniqueness in the tame fixed-ring step. |
| `primesOver_under_eq_singleton (m over mP)` | The original maximal ideal is the unique branch over its wild-fixed contraction. |
| `primesOver_under_eq_singleton_of_le (mP over mD)` | The composite fixed-ring step also has a singleton prime fiber, so consumers need not compose uniqueness witnesses. |
| `primesOver_under_eq_singleton (m over mI)` | Uniqueness above the inertia contraction records the unramified fixed-ring branch directly. |
| `primesOver_under_eq_singleton (m over mD)` | Uniqueness above the decomposition contraction completes the branch diagram at the ambient integral closure. |
| `etaleAt_of_inertia_le (A to B[D])` | Containment of inertia in the chosen subgroup is the weakest group condition ensuring etaleness at its fixed-ring contraction. |
| `FixedPoints.ResidueField.baseMap_bijective` | The base and decomposition-fixed residue fields are canonically the same; bijectivity avoids choosing a residue-field equivalence. |
| `etaleAt_of_inertia_le_of_le (B[D] to B[I])` | The relative fixed-subalgebra theorem proves etaleness for an interval of subgroups and reuses the same inertia-containment criterion. |
| `Invariant.Decomposition.isGalois (kappaI over kappaD)` | The residue extension at the decomposition/inertia step is packaged as Galois for direct use by field-theoretic APIs. |
| `Invariant.Decomposition.residueHom_bijective (D/I)` | The residue automorphism map realizes the quotient `D / I` as that Galois group. |
| `FixedPoints.etaleAt_inertia (A to B[I])` | The base-to-inertia fixed ring receives a direct etaleness theorem, removing the need to compose the two preceding etale steps. |
| `ramificationIdx_eq_tameCard (B[I] to B[P])` | The ramification index of the tame fixed-ring step equals the cardinality of tame inertia. |
| `residueMap_bijective (kappaI to kappaP)` | The tame step has unchanged residue field, stated by bijectivity of the canonical residue map rather than a selected equivalence. |
| `ramificationIdx_coprime_of_charP (B[I] to B[P])` | The tame-step ramification index is prime to the source residue characteristic, isolating the arithmetic meaning of tameness. |
| `ramificationIdx_eq_tameCard (B[D] to B[P])` | The composite decomposition-to-wild step has the same tame ramification index because the decomposition-to-inertia step is unramified. |
| `residue_isSeparable (kappaD to kappaP)` | Residue separability for the composite step is exposed independently of its ramification-index formula. |
| `ramificationIdx_coprime_of_charP (B[D] to B[P])` | Coprimality is restated at the composite level so callers do not transport residue characteristics manually. |
| `base_ramificationIdx_eq_tameCard` | The base-to-wild fixed-ring ramification index is identified directly with tame inertia cardinality. |
| `base_residue_isSeparable` | The base residue field embeds separably into the wild-fixed residue field, completing the base-level tame package. |
| `base_ramificationIdx_coprime_of_charP` | Base-level coprimality gives the source-facing arithmetic statement without exposing intermediate fixed rings. |

The local names `G`, `B`, `p`, `D`, `I`, `P`, `I_t`, the three fixed fields and subalgebras,
their contractions, and their residue fields are display-only aliases for the Stacks tower.  They do
not define a parallel public interface.  Reusable declarations stay in `Ideal`, `FixedPoints`,
`IntermediateField`, and `Ideal.under`, with subgroup inclusions and canonical algebra maps explicit.
Singleton prime fibers and bijective canonical maps are preferred to chosen primes or equivalences,
so the API contains no noncanonical witness data.
