module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Small
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Colimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

-- Use the proved ringed-space certificate at the scheme's coefficient universe.
attribute [local instance] RingedSpace.Modules.isGrothendieckAbelian

/-- A discrete colimit of quasi-coherent module sheaves on a scheme is quasi-coherent.
This scheme-specific closure assertion applies to the vertex of the given ambient cocone. -/
theorem quasicoherent_of_isColimit_discrete (X : Scheme.{u}) {I : Type u}
    (F : Discrete I ⥤ X.toRingedSpace.Modules) (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ i, (F.obj i).IsQuasicoherent) : c.pt.IsQuasicoherent := by
  exact (Scheme.quasiCoherentModuleProperty X).prop_of_isColimit hc hF

private instance quasiCoherent_closedUnderCoproducts (X : Scheme.{u}) (I : Type u) :
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace).IsClosedUnderColimitsOfShape
      (Discrete I) := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨F, hF⟩
  exact quasicoherent_of_isColimit_discrete X
    F (colimit.cocone F) (colimit.isColimit F) hF

/-- The ambient coproduct of a scheme-universe family with quasicoherent cohomology
again has quasicoherent cohomology. This is the geometric closure assertion of
Stacks, Tag 08DT; the colimit itself is the ambient derived colimit. -/
theorem coproduct_hasQuasicoherentCohomology (X : Scheme.{u}) (I : Type u)
    (F : Discrete I ⥤ X.toRingedSpace.ModuleDerived) [HasColimit F]
    (hF : ∀ i, DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) (F.obj i)) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) (colimit F) := by
  letI : ∀ n : ℤ, PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.homologyFunctor X.toRingedSpace.Modules n) :=
    fun n ↦ DerivedCategory.CohomologyIn.homologyFunctor_preservesCoproducts_of_exact n
  letI := DerivedCategory.CohomologyIn.closedUnderColimits
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) (J := Discrete I)
  exact (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).prop_colimit F hF

/-- Quasicoherent cohomology is closed under ambient coproducts of the prescribed size. -/
instance closedUnderCoproducts (X : Scheme.{u}) (I : Type u) :
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).IsClosedUnderColimitsOfShape
        (Discrete I) := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨F, hF⟩
  exact coproduct_hasQuasicoherentCohomology X I F hF

/-- Derived modules on a scheme whose cohomology is quasi-coherent admit coproducts indexed
by types in the scheme's universe. -/
instance hasCoproducts (X : Scheme.{u}) :
    HasCoproducts.{u}
      (DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) := by
  intro I
  letI := closedUnderCoproducts X I
  exact hasColimitsOfShape_of_closedUnderColimits (Discrete I)
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))

/-- The inclusion of derived modules with quasi-coherent cohomology into all derived modules
preserves coproducts indexed by types in the scheme's universe. -/
instance inclusionPreservesCoproducts (X : Scheme.{u}) (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (Scheme.ModuleDerived.Quasicoherent.inclusion X) := by
  infer_instance

variable (X : Scheme.{u})

/-- The explicit lift of an ambient coproduct cocone to the quasi-coherent derived subcategory. -/
noncomputable def inclusionCreatesCoproducts {I : Type u}
    (F : I → DerivedQCoh X)
    (c : Cofan (fun i ↦ (inclusion X).obj (F i)))
    (h : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) c.pt) :
    Cofan F :=
  Cofan.mk ⟨c.pt, h⟩ (fun i ↦ ObjectProperty.homMk (c.inj i))

@[simp] theorem inclusionCreatesCoproducts_pt_obj {I : Type u}
    (F : I → DerivedQCoh X)
    (c : Cofan (fun i ↦ (inclusion X).obj (F i)))
    (h : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) c.pt) :
    (inclusionCreatesCoproducts X F c h).pt.obj = c.pt := rfl

@[simp] theorem inclusionCreatesCoproducts_inj_hom {I : Type u}
    (F : I → DerivedQCoh X)
    (c : Cofan (fun i ↦ (inclusion X).obj (F i)))
    (h : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) c.pt) (i : I) :
    ((inclusionCreatesCoproducts X F c h).inj i).hom = c.inj i := rfl

/-- Named access to mathlib's canonical full-subcategory creation construction. -/
@[implicit_reducible]
noncomputable def inclusionCreatesCoproductsOfClosed (I : Type u) :
    CreatesColimitsOfShape (Discrete I) (inclusion X) :=
  createsColimitsOfShapeFullSubcategoryInclusion
    (Discrete I) (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))

/-- The explicit lift of a colimiting ambient cofan is colimiting, with descent inherited
from that same cofan. -/
noncomputable def inclusionCreatesCoproductsIsColimit {I : Type u}
    (F : I → DerivedQCoh X)
    (c : Cofan (fun i ↦ (inclusion X).obj (F i)))
    (h : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) c.pt)
    (hc : IsColimit c) : IsColimit (inclusionCreatesCoproducts X F c h) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ObjectProperty.homMk
    (hc.desc (Cofan.mk s.pt.obj (fun i ↦ (s.inj i).hom)))) ?_ ?_
  · intro s i
    apply ObjectProperty.hom_ext
    exact hc.fac _ (Discrete.mk i)
  · intro s m hm
    apply ObjectProperty.hom_ext
    apply hc.hom_ext
    intro i
    exact (congrArg (fun f ↦ f.hom) (hm i.as)).trans
      (hc.fac (Cofan.mk s.pt.obj (fun j ↦ (s.inj j).hom)) i).symm

end AlgebraicGeometry.Scheme.DerivedQCoh
