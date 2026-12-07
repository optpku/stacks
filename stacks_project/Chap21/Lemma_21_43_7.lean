module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallRepresentative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Complex.SmallRepresentative
public import StacksCheckRecall

@[expose] public section

open CategoryTheory

namespace CategoryTheory.PresheafOfModules.Cochain

/- Lemma 21.43.7 (0GYY): every representative contains a uniformly small subcomplex which is
still a representative of the same derived object. -/
@[stacks 0GYY]
#check @exists_small_representative_subcomplex

#check @derivedObjectCardinal
#check @derivedObjectCardinal_le_of_representation
#check @representationIsoOfSubcomplex
#check @representationIsoOfSubcomplex_hom
#check @derivedObjectCardinal_le_of_subcomplex
#check @boundaryStages
#check @boundaryClosure
#check @boundaryClosure_has_preimage
#check @small_boundaryClosure
#check @representative
#check @representativeι
#check @representativeι_quasiIso
#check @smallRepresentative
#check @smallRepresentativeComparison_apply
#check @diagramStages
#check @diagramClosure
#check @map_mem_diagramClosure
#check @diagramClosure_has_preimage
#check @small_diagramClosure
#check @diagramRepresentative
#check @diagramComparison
#check @diagramComparison_quasiIso
#check @smallDiagramRepresentative
#check @smallDiagramComparison_apply
#check @smallDiagramComparison_naturality
#check @smallDiagramComparison_restriction
#check @smallDiagramComparison_differential

#check @SheafOfModules.SmallRepresentative.representative
#check @SheafOfModules.SmallRepresentative.comparison
#check @SheafOfModules.SmallRepresentative.smallRepresentative
#check @SheafOfModules.SmallRepresentative.smallComparison_apply
#check @SheafOfModules.SmallRepresentative.comparison_quasiIso
#check @SheafOfModules.SmallRepresentative.diagramRepresentative
#check @SheafOfModules.SmallRepresentative.diagramComparison
#check @SheafOfModules.SmallRepresentative.diagramComparison_quasiIso
#check @SheafOfModules.SmallRepresentative.smallDiagramRepresentative
#check @SheafOfModules.SmallRepresentative.smallDiagramComparison_apply
#check @SheafOfModules.SmallRepresentative.smallDiagramComparison_naturality
#check @SheafOfModules.SmallRepresentative.smallDiagramComparison_restriction
#check @SheafOfModules.SmallRepresentative.smallDiagramComparison_differential

end CategoryTheory.PresheafOfModules.Cochain
