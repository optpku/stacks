# API Rationale: Lemma 15.113.5

| Recalled API | Design reason |
|---|---|
| `Ideal.tameExtension` | The fixed field of wild inertia is named at the ideal level so the tame extension can be reused independently of this chapter's chosen base field notation. |
| `Ideal.mem_wildInertia_iff_trivial_on_associatedGraded` | Wild inertia is characterized by trivial action on the associated graded object, connecting the group definition to the linear representation used in proofs. |
| `Ideal.wildInertia_normal_in_stabilizer` | Normality inside the decomposition group is exposed explicitly because it is the structural prerequisite for quotient actions and fixed fields. |
| `integralClosure.Tame.wildInertia_isPGroup_of_char_ne_zero` | In positive residue characteristic, wild inertia is packaged as a p-group; the characteristic hypothesis remains explicit because the characteristic-zero behavior is different. |
| `integralClosure.Tame.ringChar_eq_base` | Equality of residue characteristics removes ambiguity between the base and integral-closure residue fields in arithmetic statements. |
| `integralClosure.Tame.wildInertia_eq_bot_of_char_zero` | Characteristic zero receives a separate vanishing theorem, avoiding a fake p-group parameter when no residue prime exists. |
| `integralClosure.Tame.tameInertia_isCyclic` | Cyclicity is stated for the quotient group itself and follows from its faithful roots-of-unity character. |
| `integralClosure.Tame.tameInertiaCard_eq_ordCompl_ramificationIdx` | The cardinality formula isolates the prime-to-residue-characteristic part of the ramification index as the numerical tame invariant. |
| `integralClosure.Tame.quotientHom` | The quotient homomorphism is the canonical map from tame inertia to residue roots of unity. |
| `integralClosure.Tame.character` | The unfactored character remains public because arguments on the full inertia group should not unfold quotient representatives. |
| `integralClosure.Tame.quotientHom_mk` | The representative formula supports simplification after quotient construction without exposing its implementation. |
| `integralClosure.Tame.character_ker` | The kernel equality gives the precise relationship between the character and wild inertia. |
| `integralClosure.Tame.character_surjective` | Surjectivity records that all appropriate residue roots of unity arise from inertia. |
| `integralClosure.Tame.quotientHom_bijective` | Bijectivity packages the complete tame-inertia classification and is the preferred input for transport of finite-group structure. |
| `integralClosure.Tame.modSquareInertia_eq_wildInertia_of_isSeparable` | Under residue separability, the cotangent mod-square kernel agrees with wild inertia, linking the filtration and character descriptions. |
| `Ideal.Cotangent.inertiaRepresentation_ker` | The kernel of the cotangent representation is exposed independently of separability so filtration arguments can use the exact representation-level statement. |
| `Ideal.Cotangent.tameResidueDet_mk` | The determinant formula on quotient representatives is the computational bridge from the cotangent representation to the tame character. |
| `AddSubgroup.mem_inertia` | The membership criterion exposes inertia as trivial residue action and avoids unfolding the subgroup carrier in elementwise proofs. |

The API is layered from intrinsic groups and fields, through associated-graded and cotangent
representations, to the roots-of-unity classification.  Characteristic-zero and positive-
characteristic results stay separate so neither public theorem carries irrelevant witnesses.  Map
definitions, evaluation rules, kernels, and bijectivity are distinct because each has genuine
downstream uses.
