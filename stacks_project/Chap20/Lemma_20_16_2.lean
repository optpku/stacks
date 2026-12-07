module

public import ReasLib.Topology.Sheaf.Cohomology.Cech.Compact
import StacksCheckRecall

@[expose] public section

/- Lemma 20.16.2 (09V2): on a Hausdorff quasi-compact space, the canonical global Cech
comparison from the open-cover refinement system is an isomorphism in every degree. -/
@[stacks 09V2]
#check @TopCat.Sheaf.Cohomology.Cech.CompactHausdorff.isIsomorphic

#check @TopCat.Sheaf.Cohomology.Cech.canonicalComparison

#check @TopCat.Sheaf.Cohomology.Cech.RefinementComparison
#check @TopCat.Sheaf.Cohomology.Cech.RefinementComparison.IsColimitIso
#check @TopCat.Sheaf.Cohomology.Cech.Comparison.hom
#check @TopCat.Sheaf.Cohomology.Cech.Comparison.isIso_app
#check @TopCat.Sheaf.Cohomology.Cech.Comparison.isIso
#check @TopCat.Sheaf.Cohomology.Cech.Comparison.iso
