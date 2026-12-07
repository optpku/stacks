# API Rationale: Lemma 15.92.3

| Recalled API | Design reason |
|---|---|
| `ModuleCat.moduleLocalizationAwayTVanishing` | This is the module-level pointwise localization-away obstruction used to pass from classical adic completeness to the derived predicate. |
| `ModuleCat.localizationAwayModuleTower` | The explicit multiplication tower is concrete data for module calculations and keeps its transition maps inspectable. |
| `AdicCompletion.surjective_of_span_eq_of_generatorwise` | A finite generating set plus generatorwise precompleteness is the precise reusable criterion; the chosen generators and their evidence stay explicit. |
| `ModuleCat.isDerivedCompleteWithRespectTo_of_isAdicComplete` | Classical adic completeness implies derived completeness, exposed as the direct bridge needed by modules. |
| `ModuleCat.surjective_adicCompletion_of_isDerivedCompleteWithRespectTo` | The converse direction retained by the source is exactly surjectivity, avoiding the unjustified stronger claim of full classical completeness without separatedness. |

The facade keeps the algebraic tower, finite-generator criterion, and derived-category bridges in
their separate owners. Completeness evidence is proposition-valued and explicit where it belongs to
a selected ideal/module pair; no temporary instances are introduced.
