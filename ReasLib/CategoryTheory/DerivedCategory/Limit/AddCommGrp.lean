module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat.Sequential
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Existence
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Limit.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.InverseSystem.Milnor.CochainComplex
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.AddCommGrp
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Envelope

/-!
# Derived Sequential Limits of Abelian Groups

This leaf gives the reusable abelian-group specialization of the sequential derived-limit API.
The textbook-facing results are stated using the canonical `DerivedLimit` and `Functor` owners;
the explicit Milnor cochain complex is kept as concrete data rather than replaced by an
unspecified derived-limit witness.
@stack 07KW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe v

namespace CategoryTheory.SequentialInverseSystem.IsMittagLeffler.Limit

/-- Lemma 15.87.1 (3) [07KW]: a Mittag-Leffler tower of abelian groups is right acyclic for the
ordinary inverse-limit functor. -/
@[stacks 07KW]
theorem rightAcyclic
    (A : SequentialInverseSystem AddCommGrpCat.{v})
    (hA : A.IsMittagLeffler) :
    Functor.RightAcyclic.Bounded
      (CategoryTheory.Limits.lim :
        SequentialInverseSystem AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v}) A := sorry

end CategoryTheory.SequentialInverseSystem.IsMittagLeffler.Limit

namespace CategoryTheory.DerivedLimit

namespace RightDerived

/-- Lemma 15.87.1 (1) [07KW]: the ordinary `p`th right-derived functor of sequential inverse
limit on abelian groups vanishes for every `p > 1`. -/
@[stacks 07KW]
theorem isZero_of_one_lt
    (A : SequentialInverseSystem AddCommGrpCat.{v})
    (p : ℕ) (hp : 1 < p) :
    IsZero ((rightDerived (A := AddCommGrpCat.{v}) p).obj A) := sorry

end RightDerived

namespace RightAcyclic

/-- Lemma 15.87.1 (3), together with the finite-prefix Mittag-Leffler envelope: every sequential
system of abelian groups embeds into one that is bounded right acyclic for inverse limit. -/
@[stacks 07KW]
instance hasMonoEmbedding :
    CategoryTheory.ObjectProperty.HasMonoEmbedding
      (Functor.RightAcyclic.Bounded
        (CategoryTheory.Limits.lim :
          SequentialInverseSystem AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v})) := sorry

end RightAcyclic

namespace Vanishes

/-- The degree-two vanishing bound for sequential inverse limit, packaged in the form consumed by
the generic unbounded right-acyclic resolution API. -/
theorem inDegree_two :
    Functor.RightDerived.Bounded.Vanishes.inDegree
      (CategoryTheory.Limits.lim :
        SequentialInverseSystem AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v}) 2 := sorry

end Vanishes

namespace Milnor

set_option backward.isDefEq.respectTransparency false

open SequentialInverseSystem.FiniteProductEnvelope

/-- The existing stagewise split-exact augmentation becomes invertible after localization. -/
theorem augmentation_Q_isIso (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    IsIso (DerivedCategory.Q.map (augmentation A)) := by
  letI := augmentation_quasiIso A
  infer_instance

/-- Both nonzero terms of the finite-prefix resolution are ML; its other terms are zero. -/
theorem resolution_term_rightAcyclic
    (A : SequentialInverseSystem AddCommGrpCat.{v}) (n : ℤ) :
    Functor.RightAcyclic.Bounded
      (lim : SequentialInverseSystem AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v})
      ((resolution A).X n) := by
  change Functor.RightAcyclic.Bounded _ (resolutionTerm A n)
  unfold resolutionTerm
  split_ifs with h₀ h₁
  · exact SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic _
      (isMittagLeffler A)
  · exact SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic _
      (prefixTower_isMittagLeffler A)
  · exact Functor.RightAcyclic.Bounded.Computation.zero_mem _

/-- The canonical cochain unit computes inverse limit on the actual envelope resolution. -/
theorem resolution_cochainUnit_isIso (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    IsIso ((cochainUnit AddCommGrpCat.{v}).app (resolution A)) := by
  let F := (lim : SequentialInverseSystem AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v})
  let K : CochainComplex.TermsIn ℤ (Functor.RightAcyclic.Bounded F) :=
    ⟨resolution A, resolution_term_rightAcyclic A⟩
  letI := isRightDerived AddCommGrpCat.{v}
  letI : IsIso ((unit AddCommGrpCat.{v}).app
      ((HomotopyCategory.quotient _ (up ℤ)).obj (resolution A))) :=
    Functor.RightAcyclic.Unbounded.Termwise.unit_isIso F
      (functor AddCommGrpCat.{v}) (unit AddCommGrpCat.{v}) 2 Vanishes.inDegree_two K
  change IsIso ((Functor.RightDerived.Homotopy.cochainUnit F).app (resolution A))
  change IsIso ((Functor.Homotopy.cochainIso F).inv.app (resolution A) ≫
    (unit AddCommGrpCat.{v}).app
      ((HomotopyCategory.quotient _ (up ℤ)).obj (resolution A)) ≫
    (Functor.associator (HomotopyCategory.quotient _ (up ℤ)) DerivedCategory.Qh
      (functor AddCommGrpCat.{v})).hom.app (resolution A) ≫
    (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _)
      (functor AddCommGrpCat.{v})).hom.app (resolution A))
  haveI : IsIso ((Functor.Homotopy.cochainIso F).inv.app (resolution A)) := inferInstance
  haveI : IsIso ((Functor.associator (HomotopyCategory.quotient _ (up ℤ))
      DerivedCategory.Qh (functor AddCommGrpCat.{v})).hom.app (resolution A)) := inferInstance
  haveI : IsIso ((Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _)
      (functor AddCommGrpCat.{v})).hom.app (resolution A)) := inferInstance
  infer_instance

/-- The specified comparison: the coordinate complex isomorphism, the derived-functor unit on
`[B → C]`, and the inverse of the localized augmentation. -/
noncomputable def milnorComparison (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    DerivedCategory.Q.obj A.milnorCochainComplex ⟶
      (DerivedLimit.functor AddCommGrpCat.{v}).obj
        ((DerivedCategory.singleFunctor (SequentialInverseSystem AddCommGrpCat.{v}) 0).obj A) := by
  letI : QuasiIso (augmentation A) := augmentation_quasiIso A
  let γ : (DerivedCategory.singleFunctor (SequentialInverseSystem AddCommGrpCat.{v}) 0).obj A ⟶
      DerivedCategory.Q.obj (resolution A) := DerivedCategory.Q.map (augmentation A)
  letI : IsIso γ := augmentation_Q_isIso A
  exact DerivedCategory.Q.map (milnorIsoLimitResolution A).hom ≫
    (cochainUnit AddCommGrpCat.{v}).app (resolution A) ≫
    (DerivedLimit.functor AddCommGrpCat.{v}).map
      (inv γ)

/-- Each of the three specified factors of the Milnor comparison is invertible. -/
theorem milnorComparison_isIso (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    IsIso (milnorComparison A) := by
  letI : QuasiIso (augmentation A) := augmentation_quasiIso A
  letI := resolution_cochainUnit_isIso A
  unfold milnorComparison
  infer_instance

/-- Lemma 15.87.1 (2) [07KW]: the canonical comparison identifies the explicit two-term Milnor
complex with the derived inverse limit of a degree-zero inverse system. -/
@[stacks 07KW]
noncomputable def singleIso (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    DerivedCategory.Q.obj A.milnorCochainComplex ≅
      (DerivedLimit.functor AddCommGrpCat.{v}).obj
        ((DerivedCategory.singleFunctor (SequentialInverseSystem AddCommGrpCat.{v}) 0).obj A) := by
  letI := milnorComparison_isIso A
  exact asIso (milnorComparison A)

/-- The forward map of `singleIso` is the specified Milnor comparison. -/
@[simp]
theorem singleIso_hom (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    (singleIso A).hom = milnorComparison A := rfl

/-- The former existence-only statement follows from the specified comparison isomorphism. -/
theorem singleIso_nonempty (A : SequentialInverseSystem AddCommGrpCat.{v}) :
    Nonempty
      (DerivedCategory.Q.obj A.milnorCochainComplex ≅
        (DerivedLimit.functor AddCommGrpCat.{v}).obj
          ((DerivedCategory.singleFunctor (SequentialInverseSystem AddCommGrpCat.{v}) 0).obj A)) :=
  ⟨singleIso A⟩

end Milnor

end CategoryTheory.DerivedLimit

namespace CategoryTheory.SequentialInverseSystem.IsMittagLeffler

/-- The first derived inverse limit of a Mittag-Leffler tower of abelian groups is zero. -/
theorem r1_isZero
    (A : SequentialInverseSystem AddCommGrpCat.{v})
    (hA : A.IsMittagLeffler) :
    IsZero (CategoryTheory.DerivedLimit.R1 A) := sorry

end CategoryTheory.SequentialInverseSystem.IsMittagLeffler

namespace CategoryTheory.DerivedLimit

end CategoryTheory.DerivedLimit
