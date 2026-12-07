module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallSubcomplex
public import StacksCheckRecall

@[expose] public section

open CategoryTheory

namespace CategoryTheory.PresheafOfModules.Cochain

/- Lemma 21.43.6 (0GYX): prescribed local sections are contained in a subcomplex whose
section cardinality is uniformly bounded by the maximum of a fixed cardinal and the seed
cardinality. -/
@[stacks 0GYX]
#check @exists_small_subcomplex

#check @sectionsCardinal
#check @SectionFamily.cardinal
#check @SectionFamily.IsContainedIn
#check @SectionFamily.IsContainedIn.mono
#check @subcomplexCardinal
#check @generated
#check @generatedι
#check @generatedMap
#check @generatedι_apply
#check @generatedMap_ι
#check @seed_mem_generated
#check @small_generatedSubmodule
#check @SectionSubcomplex.mapAlong
#check @SectionSubcomplex.mapAlong_apply
#check @SectionSubcomplex.mapAlong_ι

end CategoryTheory.PresheafOfModules.Cochain
