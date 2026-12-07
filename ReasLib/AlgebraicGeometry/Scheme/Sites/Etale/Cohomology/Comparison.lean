module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Units
public import ReasLib.AlgebraicGeometry.Scheme.Sites.FunctionSheaves
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Cohomology
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- Degree-zero small étale cohomology of the units sheaf is the additive group of global units. -/
theorem h0EtaleUnitsIsomorphicGlobalUnits (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})] :
    IsIsomorphic
      ((Sheaf.functorH S.smallEtaleTopology 0).obj (Etale.Small.unitsAddSheaf S))
      (AddCommGrpCat.of (Additive Γ(S, ⊤)ˣ)) := sorry

/-- The universe-lifted first small étale cohomology group of the units sheaf is isomorphic to
the Picard group. -/
theorem h1EtaleUnitsIsomorphicPicard (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})] :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((Sheaf.functorH S.smallEtaleTopology 1).obj (Etale.Small.unitsAddSheaf S)))
      (AddCommGrpCat.of S.PicardGroup) := sorry

/-- Small étale and small Zariski cohomology of the additive structure sheaf agree in every
degree. -/
theorem etaleAdditiveCohomologyIsomorphicZariski (S : Scheme.{u}) (i : ℕ)
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasSheafify S.smallZariskiTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u})] :
    IsIsomorphic
      ((Sheaf.functorH S.smallEtaleTopology i).obj
        ((sheafCompose S.smallEtaleTopology (forget₂ RingCat AddCommGrpCat)).obj
          (Etale.Small.structureSheaf S)))
      ((Sheaf.functorH S.smallZariskiTopology i).obj
        ((sheafCompose S.smallZariskiTopology (forget₂ RingCat AddCommGrpCat)).obj
          (Zariski.Small.structureSheaf S))) := sorry

/-- The lifted small étale and small Zariski cohomology groups agree in every
degree. Both legs are the specified comparisons from scheme cohomology; no
low-universe Ext assumption or arbitrary comparison is required. -/
theorem quasicoherentEtaleCohomologyIsomorphicZariskiLarge
    (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((AssociatedModule.largeSmallSiteCohomologyFunctor .etale S i).obj
        ⟨F, inferInstance⟩)
      ((AssociatedModule.largeSmallSiteCohomologyFunctor .zariski S i).obj
        ⟨F, inferInstance⟩) := by
  exact ⟨((AssociatedModule.cohomologyIso_small_large .etale S i).app
    ⟨F, inferInstance⟩).symm ≪≫
      (AssociatedModule.cohomologyIso_small_large .zariski S i).app
        ⟨F, inferInstance⟩⟩

/-- Small étale and small Zariski cohomology of a quasi-coherent module agree in every degree. -/
theorem quasicoherentEtaleCohomologyIsomorphicZariski
    (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (i : ℕ)
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasSheafify S.smallZariskiTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u})] :
    IsIsomorphic
      ((Sheaf.functorH S.smallEtaleTopology i).obj
        ((SheafOfModules.toSheaf (AssociatedModule.smallStructureSheaf .etale S)).obj
          (AssociatedModule.small .etale S F)))
      ((Sheaf.functorH S.smallZariskiTopology i).obj
        ((SheafOfModules.toSheaf (AssociatedModule.smallStructureSheaf .zariski S)).obj
          (AssociatedModule.small .zariski S F))) := by
  letI : HasSheafify (SmallStandardTopology.etale.topology S) AddCommGrpCat.{u} :=
    ‹HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}›
  letI : HasExt.{u}
      (Sheaf (SmallStandardTopology.etale.topology S) AddCommGrpCat.{u}) :=
    ‹HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})›
  obtain ⟨etaleComparison⟩ := AssociatedModule.cohomology_isomorphic_small .etale S F i
  obtain ⟨zariskiComparison⟩ := AssociatedModule.cohomology_isomorphic_zariski S F i
  exact ⟨etaleComparison.symm ≪≫ zariskiComparison⟩

end AlgebraicGeometry.Scheme

end
