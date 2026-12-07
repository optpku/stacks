module

public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Global Cech cohomology on compact Hausdorff spaces

For a compact Hausdorff space, global Cech cohomology agrees with sheaf cohomology in every
degree.  Concrete comparison maps and the reusable filtered-colimit criterion are owned by
`Cech.ColimitComparison`; this leaf records the compact-Hausdorff theorem itself.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Cech.CompactHausdorff

variable (X : TopCat.{u + 1})
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (X.Sheaf AddCommGrpCat.{u + 1})]

/-- The canonical compact-Hausdorff Cech-to-cohomology map is an isomorphism in every degree. -/
@[stacks 09V2 "compact-Hausdorff global Cech cohomology comparison"]
theorem isIsomorphic
    [CompactSpace X] [T2Space X]
    [HasInjectiveResolutions
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1})]
    {p : ℕ} (F : X.Sheaf AddCommGrpCat.{u + 1}) :
    IsIso ((@TopCat.Sheaf.Cohomology.Cech.canonicalComparison X
      (inferInstance : HasSheafify (Opens.grothendieckTopology X)
        AddCommGrpCat.{u + 1})
      (inferInstance : HasInjectiveResolutions
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1}))
      (inferInstance : HasExt.{u + 1} (X.Sheaf AddCommGrpCat.{u + 1})) p).app F) := sorry

end TopCat.Sheaf.Cohomology.Cech.CompactHausdorff
