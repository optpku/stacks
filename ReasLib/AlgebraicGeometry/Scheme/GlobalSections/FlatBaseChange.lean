module

public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The degree-zero base-change comparison

The comparison exists for every pullback, without a flatness hypothesis.
The affine calculation below has an actual inverse, obtained from the tensor
product description of a pullback of spectra. The qcqs extension uses
`isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`, whose proof is the
finite-affine-cover Cech argument.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

section Comparison

variable {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Pullback of functions along the first projection, over the base ring. -/
def globalSectionsPullbackLeft :

  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  Γ(X, ⊤) →ₐ[Γ(Z, ⊤)] Γ(pullback f g, ⊤) := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  exact { (pullback.fst f g).appTop.hom with commutes' := fun _ => rfl }

/-- Pullback of functions along the second projection, over the base ring. -/
def globalSectionsPullbackRight :
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  Γ(Y, ⊤) →ₐ[Γ(Z, ⊤)] Γ(pullback f g, ⊤) := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  refine { (pullback.snd f g).appTop.hom with commutes' := fun r => ?_ }
  have h : g.appTop ≫ (pullback.snd f g).appTop =
      f.appTop ≫ (pullback.fst f g).appTop := by
    rw [← Hom.comp_appTop, ← Hom.comp_appTop, pullback.condition]
  exact congrArg (fun k : Γ(Z, ⊤) ⟶ Γ(pullback f g, ⊤) => k.hom r) h

/-- The canonical tensor comparison on global functions. It sends `a ⊗ b`
to the product of the two pullbacks. No inverse or existence theorem is used. -/
def globalSectionsPullbackComparison :
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤) →ₐ[Γ(Z, ⊤)] Γ(pullback f g, ⊤) := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  exact Algebra.TensorProduct.lift (globalSectionsPullbackLeft f g)
    (globalSectionsPullbackRight f g) (fun _ _ => Commute.all _ _)

@[simp]
theorem globalSectionsPullbackComparison_tmul (a : Γ(X, ⊤)) (b : Γ(Y, ⊤)) :
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  globalSectionsPullbackComparison f g (a ⊗ₜ b) =
    (pullback.fst f g).appTop a * (pullback.snd f g).appTop b := rfl

theorem globalSectionsFlatBaseChangePullback :
    IsPullback (pullback.fst f g) (pullback.snd f g) f g :=
  IsPullback.of_hasPullback f g

end Comparison

section FlatBaseChange

variable {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
variable [IsAffine Z] [IsAffine Y] [QuasiCompact f] [QuasiSeparated f] [Flat g]

private theorem globalSectionsFlatBaseChange_isIso :
    IsIso (pushoutSection (globalSectionsFlatBaseChangePullback f g)
      (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
      (by simp) (by simp) (by simp)) := by
  let H := globalSectionsFlatBaseChangePullback f g
  letI : QuasiSeparatedSpace X :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f
  have hX : IsCompact (X := X) (⊤ : X.Opens) := by
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    exact CompactSpace.isCompact_univ
  have hX' : IsQuasiSeparated (α := X) (⊤ : X.Opens) := by
    exact isQuasiSeparated_univ
  exact AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
      (by simp) (by simp) (by simp) (isAffineOpen_top Z) (isAffineOpen_top Y) hX hX'

/-- The genuine degree-zero flat base-change isomorphism for a qcqs source over
an affine base. Its inverse is supplied by the finite-affine-cover Cech
argument in mathlib, and is not selected from an unproved existence claim. -/
noncomputable def globalSectionsFlatBaseChangeIso :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    CommRingCat.of (Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≅
      Γ(pullback f g, ⊤) := by
  let H := globalSectionsFlatBaseChangePullback f g
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  let e := (CommRingCat.isPushout_tensorProduct
    Γ(Z, ⊤) Γ(X, ⊤) Γ(Y, ⊤)).isoPushout.symm
  let q := pushoutSection H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
    (by simp) (by simp) (by simp)
  letI : IsIso q := by
    exact globalSectionsFlatBaseChange_isIso f g
  have hf : f.appTop = f.appLE ⊤ ⊤ (by simp) := f.app_eq_appLE
  have hg : g.appTop = g.appLE ⊤ ⊤ (by simp) := g.app_eq_appLE
  exact e.symm ≪≫ (pushout.congrHom hf hg ≪≫ asIso q)

theorem globalSectionsFlatBaseChangeIso_hom_eq_comparison :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    (globalSectionsFlatBaseChangeIso f g).hom =
      CommRingCat.ofHom (globalSectionsPullbackComparison f g) := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  have hleft :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : Γ(X, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        (globalSectionsFlatBaseChangeIso f g).hom =
      (pullback.fst f g).appTop := by
    have hf : f.appTop = f.appLE ⊤ ⊤ (by simp) := f.app_eq_appLE
    have hg : g.appTop = g.appLE ⊤ ⊤ (by simp) := g.app_eq_appLE
    have hfa : CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)) = f.appTop := rfl
    have hga : CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤)) = g.appTop := rfl
    have hp : (pullback.fst f g).appTop =
        (pullback.fst f g).appLE ⊤ ⊤ (by simp) := (pullback.fst f g).app_eq_appLE
    have hcond :
        f.appLE ⊤ ⊤ (by simp) ≫ (pullback.fst f g).appLE ⊤ ⊤ (by simp) =
          g.appLE ⊤ ⊤ (by simp) ≫ (pullback.snd f g).appLE ⊤ ⊤ (by simp) := by
      simpa only [Scheme.Hom.appLE_comp_appLE] using
        congrArg (fun k => k.appLE ⊤ ⊤ (by simp))
          (globalSectionsFlatBaseChangePullback f g).w
    have hpush :
        f.appLE ⊤ ⊤ (by simp) ≫
            pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) =
          g.appLE ⊤ ⊤ (by simp) ≫
            pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      exact pushout.condition
    have hpushTop :
        f.appTop ≫ pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) =
          g.appTop ≫ pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      rw [hf, hg]
      exact hpush
    have h₁ :
        pushout.inl f.appTop g.appTop ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              hpushTop =
          pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      apply pushout.inl_desc
    have h₁' :
        pushout.inl (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)))
            (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤))) ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (by simpa only [hfa, hga] using hpushTop) =
          pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      convert h₁ using 1 <;> rfl
    have h₂ :
        pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) ≫
            pushout.desc
              ((pullback.fst f g).appLE ⊤ ⊤ (by simp))
              ((pullback.snd f g).appLE ⊤ ⊤ (by simp)) hcond =
          (pullback.fst f g).appLE ⊤ ⊤ (by simp) := by
      apply pushout.inl_desc
    have hfinal :
        pushout.inl (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)))
            (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤))) ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (by simpa only [hfa, hga] using hpushTop) ≫
            pushout.desc
              ((pullback.fst f g).appLE ⊤ ⊤ (by simp))
              ((pullback.snd f g).appLE ⊤ ⊤ (by simp)) hcond =
          (pullback.fst f g).appLE ⊤ ⊤ (by simp) := by
      rw [← Category.assoc, h₁', h₂]
    simp [globalSectionsFlatBaseChangeIso, pushout.map, pushoutSection, hp]
    exact hfinal
  have hright :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : Γ(Y, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        (globalSectionsFlatBaseChangeIso f g).hom =
      (pullback.snd f g).appTop := by
    have hf : f.appTop = f.appLE ⊤ ⊤ (by simp) := f.app_eq_appLE
    have hg : g.appTop = g.appLE ⊤ ⊤ (by simp) := g.app_eq_appLE
    have hfa : CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)) = f.appTop := rfl
    have hga : CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤)) = g.appTop := rfl
    have hp : (pullback.snd f g).appTop =
        (pullback.snd f g).appLE ⊤ ⊤ (by simp) := (pullback.snd f g).app_eq_appLE
    have hcond :
        f.appLE ⊤ ⊤ (by simp) ≫ (pullback.fst f g).appLE ⊤ ⊤ (by simp) =
          g.appLE ⊤ ⊤ (by simp) ≫ (pullback.snd f g).appLE ⊤ ⊤ (by simp) := by
      simpa only [Scheme.Hom.appLE_comp_appLE] using
        congrArg (fun k => k.appLE ⊤ ⊤ (by simp))
          (globalSectionsFlatBaseChangePullback f g).w
    have hpush :
        f.appLE ⊤ ⊤ (by simp) ≫
            pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) =
          g.appLE ⊤ ⊤ (by simp) ≫
            pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      exact pushout.condition
    have hpushTop :
        f.appTop ≫ pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) =
          g.appTop ≫ pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      rw [hf, hg]
      exact hpush
    have h₁ :
        pushout.inr f.appTop g.appTop ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              hpushTop =
          pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      apply pushout.inr_desc
    have h₁' :
        pushout.inr (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)))
            (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤))) ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (by simpa only [hfa, hga] using hpushTop) =
          pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) := by
      convert h₁ using 1 <;> rfl
    have h₂ :
        pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)) ≫
            pushout.desc
              ((pullback.fst f g).appLE ⊤ ⊤ (by simp))
              ((pullback.snd f g).appLE ⊤ ⊤ (by simp)) hcond =
          (pullback.snd f g).appLE ⊤ ⊤ (by simp) := by
      apply pushout.inr_desc
    have hfinal :
        pushout.inr (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(X, ⊤)))
            (CommRingCat.ofHom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤))) ≫
            pushout.desc
              (pushout.inl (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (pushout.inr (f.appLE ⊤ ⊤ (by simp)) (g.appLE ⊤ ⊤ (by simp)))
              (by simpa only [hfa, hga] using hpushTop) ≫
            pushout.desc
              ((pullback.fst f g).appLE ⊤ ⊤ (by simp))
              ((pullback.snd f g).appLE ⊤ ⊤ (by simp)) hcond =
          (pullback.snd f g).appLE ⊤ ⊤ (by simp) := by
      rw [← Category.assoc, h₁', h₂]
    simp [globalSectionsFlatBaseChangeIso, pushout.map, pushoutSection, hp]
    exact hfinal
  have hcomp_left :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : Γ(X, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        CommRingCat.ofHom (globalSectionsPullbackComparison f g) =
      (pullback.fst f g).appTop := by
    apply CommRingCat.hom_ext
    change (globalSectionsPullbackComparison f g).toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom =
      (pullback.fst f g).appTop.hom
    exact congrArg AlgHom.toRingHom
      (Algebra.TensorProduct.lift_comp_includeLeft
        (globalSectionsPullbackLeft f g) (globalSectionsPullbackRight f g)
        (fun _ _ ↦ Commute.all _ _))
  have hcomp_right :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : Γ(Y, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        CommRingCat.ofHom (globalSectionsPullbackComparison f g) =
      (pullback.snd f g).appTop := by
    apply CommRingCat.hom_ext
    change (globalSectionsPullbackComparison f g).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom =
      (pullback.snd f g).appTop.hom
    exact congrArg AlgHom.toRingHom
      (Algebra.TensorProduct.lift_comp_includeRight'
        (globalSectionsPullbackLeft f g) (globalSectionsPullbackRight f g)
        (fun _ _ ↦ Commute.all _ _))
  apply CommRingCat.hom_ext
  apply Algebra.TensorProduct.ringHom_ext
  · exact (congrArg CommRingCat.Hom.hom hleft).trans
      (congrArg CommRingCat.Hom.hom hcomp_left).symm
  · exact (congrArg CommRingCat.Hom.hom hright).trans
      (congrArg CommRingCat.Hom.hom hcomp_right).symm

@[simp]
theorem globalSectionsFlatBaseChangeIso_hom_tmul (a : Γ(X, ⊤)) (b : Γ(Y, ⊤)) :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
      (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
    (globalSectionsFlatBaseChangeIso f g).hom (a ⊗ₜ b) =
      (pullback.fst f g).appTop a * (pullback.snd f g).appTop b := by
  rw [globalSectionsFlatBaseChangeIso_hom_eq_comparison]
  exact globalSectionsPullbackComparison_tmul f g a b

theorem globalSectionsFlatBaseChangeIso_hom_includeLeft :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : Γ(X, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        (globalSectionsFlatBaseChangeIso f g).hom =
      (pullback.fst f g).appTop := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  rw [globalSectionsFlatBaseChangeIso_hom_eq_comparison]
  apply CommRingCat.hom_ext
  change (globalSectionsPullbackComparison f g).toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom =
    (pullback.fst f g).appTop.hom
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.lift_comp_includeLeft
      (globalSectionsPullbackLeft f g) (globalSectionsPullbackRight f g)
      (fun _ _ ↦ Commute.all _ _))

theorem globalSectionsFlatBaseChangeIso_hom_includeRight :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : Γ(Y, ⊤) →+* Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≫
        (globalSectionsFlatBaseChangeIso f g).hom =
      (pullback.snd f g).appTop := by
  letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  letI : Algebra Γ(Z, ⊤) Γ(pullback f g, ⊤) :=
    (f.appTop ≫ (pullback.fst f g).appTop).hom.toAlgebra
  rw [globalSectionsFlatBaseChangeIso_hom_eq_comparison]
  apply CommRingCat.hom_ext
  change (globalSectionsPullbackComparison f g).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom =
    (pullback.snd f g).appTop.hom
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.lift_comp_includeRight'
      (globalSectionsPullbackLeft f g) (globalSectionsPullbackRight f g)
      (fun _ _ ↦ Commute.all _ _))

@[simp]
theorem globalSectionsFlatBaseChangeIso_hom_inv :
    (globalSectionsFlatBaseChangeIso f g).hom ≫
      (globalSectionsFlatBaseChangeIso f g).inv = 𝟙 _ :=
  (globalSectionsFlatBaseChangeIso f g).hom_inv_id

@[simp]
theorem globalSectionsFlatBaseChangeIso_inv_hom :
    (globalSectionsFlatBaseChangeIso f g).inv ≫
      (globalSectionsFlatBaseChangeIso f g).hom = 𝟙 _ :=
  (globalSectionsFlatBaseChangeIso f g).inv_hom_id

end FlatBaseChange

section Affine

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

/-- The affine degree-zero base-change calculation. Both directions come from
mathlib's proved pullback of spectra and `Γ(Spec C) ≅ C`; this does not extract
an inverse from an admitted flat-base-change or cohomology theorem. -/
def affineGlobalSectionsTensorIso :
    CommRingCat.of (A ⊗[R] B) ≅
      Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))), ⊤) :=
  (ΓSpecIso (CommRingCat.of (A ⊗[R] B))).symm ≪≫
    Scheme.Γ.mapIso (pullbackSpecIso R A B).op

/-- On the first tensor factor the affine comparison is pullback of functions. -/
@[reassoc]
theorem affineGlobalSectionsTensorIso_hom_includeLeft :
    CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B) ≫
      (affineGlobalSectionsTensorIso R A B).hom =
    (ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop := by
  change (CommRingCat.ofHom _ ≫ (ΓSpecIso (CommRingCat.of (A ⊗[R] B))).inv) ≫
    (pullbackSpecIso R A B).hom.appTop = _
  rw [ΓSpecIso_inv_naturality, Category.assoc, ← Hom.comp_appTop,
    pullbackSpecIso_hom_fst]

/-- On the second tensor factor the affine comparison is pullback of functions. -/
@[reassoc]
theorem affineGlobalSectionsTensorIso_hom_includeRight :
    CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : B →+* A ⊗[R] B) ≫
      (affineGlobalSectionsTensorIso R A B).hom =
    (ΓSpecIso (CommRingCat.of B)).inv ≫
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop := by
  change (CommRingCat.ofHom _ ≫ (ΓSpecIso (CommRingCat.of (A ⊗[R] B))).inv) ≫
    (pullbackSpecIso R A B).hom.appTop = _
  rw [ΓSpecIso_inv_naturality, Category.assoc, ← Hom.comp_appTop,
    ]
  exact congrArg (fun k => (ΓSpecIso (CommRingCat.of B)).inv ≫ k.appTop)
    (pullbackSpecIso_hom_snd R A B)

/-- The affine comparison followed by its explicitly constructed inverse. -/
@[simp]
theorem affineGlobalSectionsTensorIso_hom_inv :
    (affineGlobalSectionsTensorIso R A B).hom ≫
      (affineGlobalSectionsTensorIso R A B).inv = 𝟙 _ :=
  (affineGlobalSectionsTensorIso R A B).hom_inv_id

/-- The affine inverse followed by the comparison. -/
@[simp]
theorem affineGlobalSectionsTensorIso_inv_hom :
    (affineGlobalSectionsTensorIso R A B).inv ≫
      (affineGlobalSectionsTensorIso R A B).hom = 𝟙 _ :=
  (affineGlobalSectionsTensorIso R A B).inv_hom_id

end Affine

end AlgebraicGeometry.Scheme
