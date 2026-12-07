module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Underlying
public import ReasLib.CategoryTheory.Sites.Cohomology.Acyclic
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Acyclic module sheaves and global sections

This leaf transports total acyclicity of the underlying abelian sheaf to the
module global-sections functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace RingedSite.Hom.ModuleSections

variable (X : RingedSite.{u, v, w}) [UnivLE.{max u v, z}]

section Global

variable [HasSheafify X.siteTopology AddCommGrpCat.{z}]
variable [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]
variable [HasExt.{z} (Sheaf X.siteTopology AddCommGrpCat.{z})]

/-- Stacks 0731 (3): a module sheaf whose underlying abelian sheaf is totally acyclic is
bounded-below right acyclic for module global sections. -/
@[stacks 0731 "(3), module global sections"]
theorem rightAcyclicForGlobalSections
    (F : ModuleCat.{z} X)
    [Sheaf.IsTotallyAcyclic
      ((SheafOfModules.toSheaf.{z} X.structureSheaf).obj F)] :
    Functor.RightAcyclic.Bounded
      (moduleGlobalSectionsAdditiveFunctor.{z} X) F := sorry

end Global

section Object

variable [HasSheafify X.siteTopology AddCommGrpCat.{z}]
variable [HasExt.{z} (Sheaf X.siteTopology AddCommGrpCat.{z})]

/-- Stacks 0731 (1): a module sheaf whose underlying abelian sheaf is totally acyclic is
bounded-below right acyclic for sections over every object of the site. -/
@[stacks 0731 "(1)"]
theorem rightAcyclicForObject (U : X) (F : ModuleCat.{z} X)
    [Sheaf.IsTotallyAcyclic
      ((SheafOfModules.toSheaf.{z} X.structureSheaf).obj F)] :
    Functor.RightAcyclic.Bounded (Underlying.sections.{z} X U) F := sorry

end Object

/-- Checking a map of section complexes after forgetting its module action loses
no quasi-isomorphism information. This applies to unbounded complexes and, in
particular, to the actual target replacement augmentation in Leray comparisons. -/
theorem quasiIso_sections_iff (U : X.carrier)
    {K L : CochainComplex (ModuleCat.{z} X) ℤ} (a : K ⟶ L) :
    QuasiIso (((Underlying.sections.{z} X U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map a) ↔
    QuasiIso (((SheafOfModules.evaluation.{z} X.structureSheaf (Opposite.op U)
      ).mapHomologicalComplex (ComplexShape.up ℤ)).map a) := by
  let G := sectionForget.{z} X U
  letI : CategoryTheory.Limits.PreservesFiniteColimits G :=
    { preservesFiniteColimits := fun J _ _ =>
      _root_.ModuleCat.forget₂PreservesColimitsOfShape.{z, w, 0, 0}
        (X.structureSheaf.obj.obj (Opposite.op U)) J }
  letI : G.PreservesHomology := Functor.preservesHomologyOfExact G
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (((SheafOfModules.evaluation.{z} X.structureSheaf (Opposite.op U)
      ).mapHomologicalComplex (ComplexShape.up ℤ)).map a) G

end RingedSite.Hom.ModuleSections
