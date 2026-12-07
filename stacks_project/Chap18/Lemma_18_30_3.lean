module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.QuasiCompact
import StacksCheckRecall

@[expose] public section

/- The printed (1) is false: at the empty open, the initial sheaf has one section, not zero. -/
/- Corrected (1): sections over a quasi-compact object preserve filtered colimits with
monomorphic transition maps (0738 (3)). -/
@[stacks 0935 "(1), corrected via 0738 (3)"]
#check @CategoryTheory.Coverage.QuasiCompactObject.sheafSectionsPreservesFilteredColimitOfMono

/- Lemma 18.30.3 (2), owner-level refinement: module-valued evaluation preserves coproducts. -/
@[stacks 0935 "(2), module-valued"]
#check @CategoryTheory.Coverage.QuasiCompactObject.moduleEvaluationPreservesCoproducts

/- Lemma 18.30.3 (2): forgetting the scalar action recovers the stated additive-sections
functor to `AddCommGrpCat`. -/
@[stacks 0935 "(2)"]
#check @CategoryTheory.Coverage.QuasiCompactObject.moduleEvaluationForgetPreservesCoproducts

/- Sieve-saturated specializations remain available for clients starting from a Grothendieck
topology rather than a chosen coverage. -/
#check @CategoryTheory.GrothendieckTopology.QuasiCompactObject.sheafSections_preservesFilteredColimit_of_mono
#check @SheafOfModules.evaluation_preservesCoproducts_of_quasiCompact
#check @SheafOfModules.evaluationForget_preservesCoproducts_of_quasiCompact
