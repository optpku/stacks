module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bimod.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of flat modules over cochain monoids

This file owns the shape-polymorphic colimit API for relative graded flatness, relative
K-flatness, and their fixed-base conjunction.  The hypotheses separate the three mechanisms used
by the statements: existence of module colimits, exactness in the ambient category, and
cocontinuity of the relevant forgetful and balanced tensor functors.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v uI vI

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory (CochainComplex C ℤ)]
variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {A : Mon (CochainComplex C ℤ)}

namespace IsGradedFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [PreservesColimitsOfShape I (forgetToGradedRight A)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

set_option backward.isDefEq.respectTransparency false in
/-- An exact colimit of graded-flat right modules over a cochain monoid is graded-flat. -/
@[stacks 0FSD "generic graded-flat exact colimits"]
theorem colimit_of_exact (F : I ⥤ RightModule A)
    (hF : ∀ i, IsGradedFlat (F.obj i)) :
    IsGradedFlat (colimit F) := by
  let U := forgetToGradedRight A
  let T : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A) ⥤
      I ⥤ GradedObject ℤ C :=
    { obj := fun N ↦ F ⋙ U ⋙ LeftModule.tensorFunctor N
      map := fun {N N'} f ↦
        { app := fun i ↦ (tensorFunctor (U.obj (F.obj i))).map f
          naturality := fun i j a ↦
            congrArg _root_.Bimod.Hom.hom
              (_root_.Bimod.whisker_exchange_bimod (U.map (F.map a)) f).symm }
      map_id := fun N ↦ by
        apply NatTrans.ext
        funext i
        exact (tensorFunctor (U.obj (F.obj i))).map_id N
      map_comp := fun f g ↦ by
        apply NatTrans.ext
        funext i
        exact (tensorFunctor (U.obj (F.obj i))).map_comp f g }
  haveI : PreservesFiniteLimits T :=
    preservesFiniteLimits_of_evaluation T (fun i ↦ (hF i).1)
  haveI : PreservesFiniteColimits T :=
    preservesFiniteColimits_of_evaluation T (fun i ↦ (hF i).2)
  let e : T ⋙ colim ≅ tensorFunctor (U.obj (colimit F)) :=
    NatIso.ofComponents
      (fun N ↦ (preservesColimitIso (U ⋙ LeftModule.tensorFunctor N) F).symm)
      (fun {N N'} f ↦ by
        apply colimit.hom_ext
        intro i
        dsimp only [Functor.comp_map, Functor.comp_obj, Iso.symm_hom]
        rw [colimit.ι_map_assoc (T.map f) i]
        change (tensorFunctor (U.obj (F.obj i))).map f ≫
            colimit.ι (F ⋙ (U ⋙ LeftModule.tensorFunctor N')) i ≫
              (preservesColimitIso (U ⋙ LeftModule.tensorFunctor N') F).inv =
          colimit.ι (F ⋙ (U ⋙ LeftModule.tensorFunctor N)) i ≫
            (preservesColimitIso (U ⋙ LeftModule.tensorFunctor N) F).inv ≫
              (tensorFunctor (U.obj (colimit F))).map f
        rw [ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact congrArg _root_.Bimod.Hom.hom
          (_root_.Bimod.whisker_exchange_bimod (U.map (colimit.ι F i)) f))
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

/-- A filtered colimit of graded-flat right modules over a cochain monoid is graded-flat whenever
the relevant filtered colimits are exact and preserved by the structural functors. -/
@[stacks 0FSD "generic graded-flat filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ RightModule A)
    (hF : ∀ i, IsGradedFlat (F.obj i)) :
    IsGradedFlat (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [PreservesColimitsOfShape (Discrete I) (forgetToGradedRight A)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

/-- A coproduct of graded-flat right modules over a cochain monoid is graded-flat whenever the
ambient coproduct is exact and the structural functors preserve it. -/
@[stacks 0FSD "generic graded-flat coproducts"]
theorem coproduct (F : I → RightModule A) (hF : ∀ i, IsGradedFlat (F i)) :
    IsGradedFlat (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsGradedFlat

namespace IsKFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

/-- An exact colimit of relatively K-flat right modules over a cochain monoid is relatively
K-flat. -/
@[stacks 0FSD "generic K-flat exact colimits"]
theorem colimit_of_exact (F : I ⥤ RightModule A)
    (hF : ∀ i, IsKFlat (F.obj i)) :
    IsKFlat (colimit F) := by
  intro N hN
  have hc := HomologicalComplex.Acyclic.colimit_of_exact
    (F ⋙ LeftModule.tensorFunctor N) (fun i ↦ hF i N hN)
  intro n
  exact (hc n).of_iso (preservesColimitIso (LeftModule.tensorFunctor N) F).symm

/-- A filtered colimit of relatively K-flat right modules over a cochain monoid is relatively
K-flat whenever the relevant filtered colimits are exact and preserved by balanced tensoring. -/
@[stacks 0FSD "generic K-flat filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ RightModule A)
    (hF : ∀ i, IsKFlat (F.obj i)) :
    IsKFlat (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

/-- A coproduct of relatively K-flat right modules over a cochain monoid is relatively K-flat
whenever ambient coproducts are exact and balanced tensoring preserves them. -/
@[stacks 0FSD "generic K-flat coproducts"]
theorem coproduct (F : I → RightModule A) (hF : ∀ i, IsKFlat (F i)) :
    IsKFlat (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsKFlat

namespace IsGoodAtBase

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [PreservesColimitsOfShape I (forgetToGradedRight A)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

/-- An exact colimit of fixed-base-good right modules over a cochain monoid remains
fixed-base-good. -/
@[stacks 0FSD "generic fixed-base-good exact colimits"]
theorem colimit_of_exact (F : I ⥤ RightModule A)
    (hF : ∀ i, IsGoodAtBase (F.obj i)) :
    IsGoodAtBase (colimit F) := by
  exact ⟨IsGradedFlat.colimit_of_exact F (fun i ↦ (hF i).1),
    IsKFlat.colimit_of_exact F (fun i ↦ (hF i).2)⟩

/-- A filtered colimit of fixed-base-good right modules over a cochain monoid remains
fixed-base-good whenever both defining flatness conditions commute with that colimit. -/
@[stacks 0FSD "generic fixed-base-good filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ RightModule A)
    (hF : ∀ i, IsGoodAtBase (F.obj i)) :
    IsGoodAtBase (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [PreservesColimitsOfShape (Discrete I) (forgetToGradedRight A)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

/-- A coproduct of fixed-base-good right modules over a cochain monoid remains fixed-base-good
whenever both ambient coproducts are exact and the structural functors preserve them. -/
@[stacks 0FSD "generic fixed-base-good coproducts"]
theorem coproduct (F : I → RightModule A) (hF : ∀ i, IsGoodAtBase (F i)) :
    IsGoodAtBase (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsGoodAtBase

namespace LeftModule

namespace IsGradedFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [PreservesColimitsOfShape I (forgetToGradedLeft A)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

set_option backward.isDefEq.respectTransparency false in
/-- An exact colimit of graded-flat left modules over a cochain monoid is graded-flat. -/
@[stacks 0FSD "generic left graded-flat exact colimits"]
theorem colimit_of_exact (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsGradedFlat (F.obj i)) :
    LeftModule.IsGradedFlat (colimit F) := by
  let U := forgetToGradedLeft A
  let T : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A) ⥤
      I ⥤ GradedObject ℤ C :=
    { obj := fun M ↦ F ⋙ U ⋙ CategoryTheory.Bimod.tensorFunctor M
      map := fun {M M'} f ↦
        { app := fun i ↦ (LeftModule.tensorFunctor (U.obj (F.obj i))).map f
          naturality := fun i j a ↦
            congrArg _root_.Bimod.Hom.hom
              (_root_.Bimod.whisker_exchange_bimod f (U.map (F.map a))) }
      map_id := fun M ↦ by
        apply NatTrans.ext
        funext i
        exact (LeftModule.tensorFunctor (U.obj (F.obj i))).map_id M
      map_comp := fun f g ↦ by
        apply NatTrans.ext
        funext i
        exact (LeftModule.tensorFunctor (U.obj (F.obj i))).map_comp f g }
  haveI : PreservesFiniteLimits T :=
    preservesFiniteLimits_of_evaluation T (fun i ↦ (hF i).1)
  haveI : PreservesFiniteColimits T :=
    preservesFiniteColimits_of_evaluation T (fun i ↦ (hF i).2)
  let e : T ⋙ colim ≅ LeftModule.tensorFunctor (U.obj (colimit F)) :=
    NatIso.ofComponents
      (fun M ↦ (preservesColimitIso (U ⋙ CategoryTheory.Bimod.tensorFunctor M) F).symm)
      (fun {M M'} f ↦ by
        apply colimit.hom_ext
        intro i
        dsimp only [Functor.comp_map, Functor.comp_obj, Iso.symm_hom]
        rw [colimit.ι_map_assoc (T.map f) i]
        change (LeftModule.tensorFunctor (U.obj (F.obj i))).map f ≫
            colimit.ι (F ⋙ (U ⋙ CategoryTheory.Bimod.tensorFunctor M')) i ≫
              (preservesColimitIso (U ⋙ CategoryTheory.Bimod.tensorFunctor M') F).inv =
          colimit.ι (F ⋙ (U ⋙ CategoryTheory.Bimod.tensorFunctor M)) i ≫
            (preservesColimitIso (U ⋙ CategoryTheory.Bimod.tensorFunctor M) F).inv ≫
              (LeftModule.tensorFunctor (U.obj (colimit F))).map f
        rw [ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
        exact congrArg _root_.Bimod.Hom.hom
          (_root_.Bimod.whisker_exchange_bimod f (U.map (colimit.ι F i))).symm)
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

/-- A filtered colimit of graded-flat left modules over a cochain monoid is graded-flat whenever
the relevant filtered colimits are exact and preserved by the structural functors. -/
@[stacks 0FSD "generic left graded-flat filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsGradedFlat (F.obj i)) :
    LeftModule.IsGradedFlat (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [PreservesColimitsOfShape (Discrete I) (forgetToGradedLeft A)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

/-- A coproduct of graded-flat left modules over a cochain monoid is graded-flat whenever the
ambient coproduct is exact and the structural functors preserve it. -/
@[stacks 0FSD "generic left graded-flat coproducts"]
theorem coproduct (F : I → LeftModule A)
    (hF : ∀ i, LeftModule.IsGradedFlat (F i)) :
    LeftModule.IsGradedFlat (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsGradedFlat

namespace IsKFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

/-- An exact colimit of relatively K-flat left modules over a cochain monoid is relatively
K-flat. -/
@[stacks 0FSD "generic left K-flat exact colimits"]
theorem colimit_of_exact (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsKFlat (F.obj i)) :
    LeftModule.IsKFlat (colimit F) := by
  intro M hM
  have hc := HomologicalComplex.Acyclic.colimit_of_exact
    (F ⋙ CategoryTheory.Bimod.tensorFunctor M) (fun i ↦ hF i M hM)
  intro n
  exact (hc n).of_iso (preservesColimitIso (CategoryTheory.Bimod.tensorFunctor M) F).symm

/-- A filtered colimit of relatively K-flat left modules over a cochain monoid is relatively
K-flat whenever the relevant filtered colimits are exact and preserved by balanced tensoring. -/
@[stacks 0FSD "generic left K-flat filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsKFlat (F.obj i)) :
    LeftModule.IsKFlat (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

/-- A coproduct of relatively K-flat left modules over a cochain monoid is relatively K-flat
whenever ambient coproducts are exact and balanced tensoring preserves them. -/
@[stacks 0FSD "generic left K-flat coproducts"]
theorem coproduct (F : I → LeftModule A)
    (hF : ∀ i, LeftModule.IsKFlat (F i)) :
    LeftModule.IsKFlat (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsKFlat

namespace IsGoodAtBase

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [PreservesColimitsOfShape I (forgetToGradedLeft A)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

/-- An exact colimit of fixed-base-good left modules over a cochain monoid remains
fixed-base-good. -/
@[stacks 0FSD "generic left fixed-base-good exact colimits"]
theorem colimit_of_exact (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsGoodAtBase (F.obj i)) :
    LeftModule.IsGoodAtBase (colimit F) := by
  exact ⟨LeftModule.IsGradedFlat.colimit_of_exact F (fun i ↦ (hF i).1),
    LeftModule.IsKFlat.colimit_of_exact F (fun i ↦ (hF i).2)⟩

/-- A filtered colimit of fixed-base-good left modules over a cochain monoid remains
fixed-base-good whenever both defining flatness conditions commute with that colimit. -/
@[stacks 0FSD "generic left fixed-base-good filtered colimits"]
theorem colimit_of_isFiltered [IsFiltered I] (F : I ⥤ LeftModule A)
    (hF : ∀ i, LeftModule.IsGoodAtBase (F.obj i)) :
    LeftModule.IsGoodAtBase (colimit F) := by
  exact colimit_of_exact F hF

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [PreservesColimitsOfShape (Discrete I) (forgetToGradedLeft A)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

/-- A coproduct of fixed-base-good left modules over a cochain monoid remains fixed-base-good
whenever both ambient coproducts are exact and the structural functors preserve them. -/
@[stacks 0FSD "generic left fixed-base-good coproducts"]
theorem coproduct (F : I → LeftModule A)
    (hF : ∀ i, LeftModule.IsGoodAtBase (F i)) :
    LeftModule.IsGoodAtBase (∐ F) := by
  exact colimit_of_exact (Discrete.functor F) (fun i ↦ hF i.as)

end Coproduct

end IsGoodAtBase

end LeftModule

end CategoryTheory.Bimod

end
