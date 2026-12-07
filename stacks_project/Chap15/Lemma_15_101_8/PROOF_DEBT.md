# API Rationale: Lemma 15.101.8

| Recalled API | Design reason |
|---|---|
| `Ideal.PowerQuotient.stageOver` | The bundled stage carries the exact quotient-ring module structure needed for reduced Ext, rather than only an underlying source-ring module. |
| `Ideal.PowerQuotient.restrictedStage` | The scalar-restricted presentation is exposed for comparison with ambient modules and source-ring linear maps. |
| `Ideal.PowerQuotient.stageIsoRestricted` | This canonical isomorphism connects the two presentations without declaring them definitionally equal or duplicating scalar actions. |
| `Ideal.PowerQuotient.mk` | The quotient map is primary data for reduction formulas and universal-property computations. |
| `IadicFiniteModuleSystem.Ext.extQuotientSystem` | The ambient Ext groups modulo positive powers form the source sequential system of the comparison. |
| `IadicFiniteModuleSystem.Ext.extReductionSystem` | Reduced-ring Ext groups form a genuinely different target system, keeping base-ring changes explicit. |
| `CategoryTheory.Abelian.Ext.linearEquiv₀_mk₀` | Degree-zero Ext is normalized to linear Hom by a canonical linear equivalence, avoiding a separate ad hoc base case. |
| `Ideal.PowerQuotient.Hom.baseHom` | A quotient-ring linear map has a canonical underlying source-ring map, which is the input to the descent criterion. |
| `Ideal.PowerQuotient.Hom.power_smul_le_ker` | The kernel containment is the exact proposition certifying that a source-linear map factors through the quotient domain. |
| `Ideal.PowerQuotient.Hom.lift` | The universal lift owns the descended quotient-ring linear map once the kernel certificate is supplied. |
| `Ideal.PowerQuotient.Hom.lift_mk` | The representative formula makes the universal lift computationally usable without unfolding quotient machinery. |
| `Ideal.PowerQuotient.Hom.restrict` | Restriction supplies the inverse direction from exact quotient-ring Hom to the source-linear model. |
| `Ideal.PowerQuotient.Hom.equiv` | The unbundled Hom equivalence states the universal property at the level needed for ordinary function transport. |
| `Ideal.PowerQuotient.Hom.linearEquiv` | The linear equivalence preserves addition and scalar structure for derived and homological constructions. |
| `IadicFiniteModuleSystem.Ext.existsComparisonRepresentative` | The theorem exposes an explicit representative carrying the uniform bound needed by the quotient-category isomorphism criterion. |
| `IadicFiniteModuleSystem.Ext.extQuotientSystem_isomorphic_extReductionSystem` | The main categorical conclusion hides the representative choice and records only the invariant isomorphism class of the two systems. |

The quotient-ring and restricted source-ring stages are separate APIs because both scalar structures
are used downstream.  The Hom universal property is decomposed into restriction, kernel certificate,
lift, and equivalence so concrete formulas do not require unfolding an opaque equivalence.  The final
system isomorphism is choice-free at the public surface even though its proof uses a representative.
