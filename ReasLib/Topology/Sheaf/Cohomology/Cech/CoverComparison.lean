module

public import ReasLib.CategoryTheory.Sites.Cech.Comparison
public import ReasLib.CategoryTheory.Sites.Cech.Precomp
public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison
public import ReasLib.Topology.OpenCover.Refinement.Quotient
public import ReasLib.Topology.Opens.Cover
public import ReasLib.Topology.Presheaf.Cech.Refinement
public import ReasLib.Topology.Sheaf.Cohomology.Bridge
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Cech

variable {X : TopCat.{u + 1}}

/-- The terminal object of the opens category is the ambient open. -/
noncomputable def topIsTerminal (X : TopCat.{u + 1}) :
    IsTerminal (⊤ : Opens X) := by
  letI : ∀ V : Opens X, Unique (V ⟶ (⊤ : Opens X)) := fun V ↦
    { default := homOfLE le_top
      uniq := fun _ ↦ Subsingleton.elim _ _ }
  exact IsTerminal.ofUnique _

/-- The slice-cover family attached to an indexed open cover. -/
abbrev coverFamily (U : OpenCover.{u + 1} X) :
    U.index → Over (⊤ : Opens X) :=
  Opens.Cover.overFamily (⊤ : Opens X) U.obj U.isCover.iSup_eq_top

/-- The slice-cover family is a covering family for the opens site over the ambient open. -/
theorem coverFamily_coversTop (U : OpenCover.{u + 1} X) :
    ((Opens.grothendieckTopology X).over (⊤ : Opens X)).CoversTop
      (coverFamily U) :=
  Opens.Cover.coversTop_overFamily (⊤ : Opens X) U.obj U.isCover.iSup_eq_top

section Source

variable
  [h_sheafify : HasSheafify (Opens.grothendieckTopology X)
    AddCommGrpCat.{u + 1}]

/-- The slice Čech complexes for an open cover are canonically identified with the ordinary
Čech complexes after forgetting the slice structure. -/
noncomputable def coverCechComplexIso (U : OpenCover.{u + 1} X) :
    (TopCat.Sheaf.forget AddCommGrpCat.{u + 1} X ⋙
      CategoryTheory.cechComplexOnPresheaves (C := Opens X) (A := AddCommGrpCat.{u + 1})
        (⊤ : Opens X) (coverFamily U)) ≅
      (TopCat.Sheaf.forget AddCommGrpCat.{u + 1} X ⋙
        TopCat.Presheaf.Cech.complexInCoefficients.{0, u + 1, u + 1} U) :=
  Functor.isoWhiskerLeft
    (TopCat.Sheaf.forget AddCommGrpCat.{u + 1} X)
    (CategoryTheory.Cech.Precomp.complexIso
      (A := AddCommGrpCat.{u + 1}) (Over.forget (⊤ : Opens X))
      (coverFamily U))

/-- The corresponding degree-`p` homology isomorphism is canonical and coefficient-natural. -/
noncomputable def coverCechCohomologyIso (U : OpenCover.{u + 1} X) (p : ℕ) :
    CategoryTheory.cechCohomologyOnSheaves.{u + 1, u + 1, u + 1}
      (Opens.grothendieckTopology X) (coverFamily U) p ≅
      (TopCat.Sheaf.forget AddCommGrpCat.{u + 1} X ⋙
        TopCat.Presheaf.Cech.cohomologyInCoefficients.{0, u + 1, u + 1} U p) :=
  Functor.isoWhiskerRight (coverCechComplexIso U)
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1}
      (ComplexShape.up ℕ) p)

end Source

/-- The selected refinement, lifted to the slice over the terminal open. -/
def coverRefinement {U V : OpenCover.{u + 1} X} (r : U.Refinement V) :
    (FormalCoproduct.mk V.index (coverFamily V) : FormalCoproduct (Over (⊤ : Opens X))) ⟶
      FormalCoproduct.mk U.index (coverFamily U) where
  f := r.toFormalCoproductHom.f
  φ i := Over.homMk (r.toFormalCoproductHom.φ i) (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Forgetting the slice commutes with the selected refinement on Čech complexes. -/
theorem coverCechComplexIso_refinement
    {U V : OpenCover.{u + 1} X} (r : U.Refinement V)
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    CategoryTheory.cechComplexMapOfRefinement (⊤ : Opens X)
        (coverFamily U) (coverFamily V) (coverRefinement r) P ≫
        (CategoryTheory.Cech.Precomp.complexIso (A := AddCommGrpCat.{u + 1})
          (Over.forget (⊤ : Opens X)) (coverFamily V)).hom.app P =
      (CategoryTheory.Cech.Precomp.complexIso (A := AddCommGrpCat.{u + 1})
          (Over.forget (⊤ : Opens X)) (coverFamily U)).hom.app P ≫
        (TopCat.Presheaf.Cech.complexMapNatTrans.{0, u + 1, u + 1} r).app P := by
  apply HomologicalComplex.hom_ext
  intro n
  let L := Over.forget (⊤ : Opens X)
  let E : (FormalCoproduct.{u + 1} (Opens X))ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    (FormalCoproduct.evalOp (Opens X) AddCommGrpCat.{u + 1}).obj P
  let AU : FormalCoproduct.{u + 1} (Over (⊤ : Opens X)) :=
    FormalCoproduct.mk U.index (coverFamily U)
  let AV : FormalCoproduct.{u + 1} (Over (⊤ : Opens X)) :=
    FormalCoproduct.mk V.index (coverFamily V)
  let J := ToType
    (SimplexCategory.mk n)
  change E.map (((FormalCoproduct.map L).map
      (FormalCoproduct.powerMap (coverRefinement r) J)).op) ≫
      E.map ((FormalCoproduct.mapPowerIso L AV J).inv.op) =
    E.map ((FormalCoproduct.mapPowerIso L AU J).inv.op) ≫
      E.map ((FormalCoproduct.powerMap r.toFormalCoproductHom J).op)
  rw [← E.map_comp, ← E.map_comp]
  apply congrArg E.map
  apply Quiver.Hom.unop_inj
  refine FormalCoproduct.hom_ext (by rfl) ?_
  intro i
  apply Subsingleton.elim

section Comparison

variable
  [h_sheafify : HasSheafify (Opens.grothendieckTopology X)
    AddCommGrpCat.{u + 1}]
  [h_injective : HasInjectiveResolutions
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1})]
  [h_ext : HasExt.{u + 1}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1})]


/-- Global sheaf cohomology in the common coefficient universe. -/
abbrev globalCohomology (p : ℕ) :
    X.Sheaf AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  @CategoryTheory.Sheaf.functorH.{u + 1, u + 1, u + 1, u + 1}
    (Opens X) (inferInstanceAs (Category.{u + 1} (Opens X)))
    (Opens.grothendieckTopology X) h_sheafify h_ext p

/-- The canonical comparison at one open-cover stage.  It first transports the ordinary
Čech complex to the slice Čech complex by `Precomp.complexIso`, then applies the fixed
resolution-induced stage map, and finally identifies cohomology over the terminal open with
ordinary global sheaf cohomology. -/
@[stacks 09UZ "canonical open-cover Cech-to-cohomology stage comparison"]
noncomputable def coverComparison (U : OpenCover.{u + 1} X) (p : ℕ) :
    (TopCat.Sheaf.forget AddCommGrpCat.{u + 1} X ⋙
      TopCat.Presheaf.Cech.cohomologyInCoefficients.{0, u + 1, u + 1} U p) ⟶
      globalCohomology (X := X) p :=
  (coverCechCohomologyIso U p).inv ≫
    CategoryTheory.Cech.Canonical.stageNatTrans.{u + 1, u + 1, u + 1}
      (coverFamily U) (coverFamily_coversTop U) p ≫
    (CategoryTheory.SiteAbelianSectionsDerived.HPrime.terminalIso.{u + 1}
      (Opens.grothendieckTopology X) (⊤ : Opens X) (topIsTerminal X) p).hom

/-- The component of the canonical stage comparison at a coefficient sheaf. -/
@[stacks 09UZ "canonical open-cover Cech-to-cohomology stage map"]
noncomputable abbrev coverComparison_app (U : OpenCover.{u + 1} X)
    (p : ℕ) (F : X.Sheaf AddCommGrpCat.{u + 1}) :
    (TopCat.Presheaf.Cech.cohomologyInCoefficients.{0, u + 1, u + 1} U p).obj F.obj ⟶
      (globalCohomology (X := X) p).obj F :=
  (coverComparison U p).app F

end Comparison

end TopCat.Sheaf.Cohomology.Cech

end
