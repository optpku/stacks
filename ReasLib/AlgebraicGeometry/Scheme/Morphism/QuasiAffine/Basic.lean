module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.FlatBaseChange

/-!
# Quasi-Affine Scheme Morphisms

This leaf owns the affine-target-local formulation of quasi-affine scheme
morphisms and its immediate separatedness and quasi-compactness consequences.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- A scheme morphism is quasi-affine when the inverse image of every affine
open of its target is a quasi-affine scheme. -/
abbrev QuasiAffineHom {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  targetAffineLocally
    (fun {Y T : Scheme} (_ : Y ⟶ T) ↦ Y.IsQuasiAffine) f

/-- Unfold quasi-affineness using bundled affine opens of the target. -/
theorem quasiAffineHom_iff_affineOpens {X S : Scheme.{u}} (f : X ⟶ S) :
    QuasiAffineHom f ↔
      ∀ U : S.affineOpens, (f ⁻¹ᵁ (U : S.Opens)).toScheme.IsQuasiAffine := Iff.rfl

/-- Unfold quasi-affineness using ordinary affine opens of the target. -/
theorem quasiAffineHom_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    QuasiAffineHom f ↔
      ∀ U : S.Opens, IsAffineOpen U → (f ⁻¹ᵁ U).toScheme.IsQuasiAffine := by
  constructor
  · intro hf U hU
    exact hf ⟨U, hU⟩
  · intro hf U
    exact hf U.1 U.2

/-- A quasi-affine morphism is separated. -/
theorem QuasiAffineHom.isSeparated
    {X S : Scheme.{u}} {f : X ⟶ S} (hf : QuasiAffineHom f) :
    IsSeparated f := by
  rw [HasAffineProperty.eq_targetAffineLocally (P := @IsSeparated)]
  intro U
  letI := hf U
  infer_instance

/-- A quasi-affine morphism is quasi-compact. -/
theorem QuasiAffineHom.quasiCompact
    {X S : Scheme.{u}} {f : X ⟶ S} (hf : QuasiAffineHom f) :
    QuasiCompact f := by
  rw [HasAffineProperty.eq_targetAffineLocally (P := @QuasiCompact)]
  intro U
  letI := hf U
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Quasi-affineness over an affine target is local for finite basic-open covers.
Localization of global sections identifies the canonical affine envelopes on
these opens, so their canonical open immersions glue. -/
theorem QuasiAffineHom.of_basicOpenCover {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (s : Finset Γ(S, ⊤)) (hs : Ideal.span (s : Set Γ(S, ⊤)) = ⊤)
    (h : ∀ r : s, (f ⁻¹ᵁ S.basicOpen r.1).toScheme.IsQuasiAffine) :
    X.IsQuasiAffine := by
  haveI : CompactSpace X :=
    (HasAffineProperty.isLocal_affineProperty (@QuasiCompact)).of_basicOpenCover f s hs
      (fun r ↦ by letI := h r; infer_instance)
  haveI : X.IsSeparated :=
    (HasAffineProperty.isLocal_affineProperty (@IsSeparated)).of_basicOpenCover f s hs
      (fun r ↦ by letI := h r; infer_instance)
  have hcover : ⨆ r : s, f ⁻¹ᵁ S.basicOpen r.1 = ⊤ := by
    have hS : ⨆ r : s, S.basicOpen r.1 = ⊤ :=
      (isAffineOpen_top S).iSup_basicOpen_eq_self_iff.mpr hs
    rw [← Scheme.Hom.preimage_iSup, hS, f.preimage_top]
  haveI : IsOpenImmersion X.toSpecΓ := by
    refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage _ fun x ↦ ?_
    have hx : x ∈ ⨆ r : s, f ⁻¹ᵁ S.basicOpen r.1 := by rw [hcover]; trivial
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    haveI : (X.basicOpen (f.appTop r.1)).toScheme.IsQuasiAffine := by
      simpa only [Scheme.preimage_basicOpen_top] using h r
    have hxr : x ∈ X.basicOpen (f.appTop r.1) := by
      simpa only [Scheme.preimage_basicOpen_top] using hr
    refine ⟨PrimeSpectrum.basicOpen (f.appTop r.1),
      (X.toSpecΓ_preimage_basicOpen (f.appTop r.1)).ge hxr, ?_⟩
    suffices IsOpenImmersion ((X.basicOpen (f.appTop r.1)).ι ≫ X.toSpecΓ) by
      convert! this <;> rw [Scheme.toSpecΓ_preimage_basicOpen]
    rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
    have hlocal : IsOpenImmersion (X.basicOpen (f.appTop r.1)).toSpecΓ := by
      dsimp [Scheme.Opens.toSpecΓ]
      infer_instance
    have := isLocalization_basicOpen_of_qcqs
      isCompact_univ isQuasiSeparated_univ (f.appTop r.1)
    exact CategoryTheory.MorphismProperty.comp_mem _ _ _ hlocal
      (IsOpenImmersion.of_isLocalization (f.appTop r.1))
  constructor

/-- The affine-target property is invariant under isomorphisms and restriction
to basic opens; finite basic-open gluing is recorded in `of_basicOpenCover`. -/
theorem QuasiAffineHom.affineTarget_isLocal :
    AffineTargetMorphismProperty.IsLocal
      (fun {X S : Scheme.{u}} (_ : X ⟶ S) ↦ X.IsQuasiAffine) where
  respectsIso := by
    apply AffineTargetMorphismProperty.respectsIso_mk
    · intro X Y S e f _ h
      letI := h
      exact Scheme.IsQuasiAffine.of_isAffineHom e.hom
    · intro X S T e f _ h
      exact h
  to_basicOpen {X S} _ f r h := by
    letI := h
    haveI : QuasiCompact f :=
      (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact) (f := f)).mpr inferInstance
    haveI : CompactSpace (f ⁻¹ᵁ S.basicOpen r).toScheme :=
      QuasiCompact.compactSpace_of_compactSpace (f ∣_ S.basicOpen r)
    exact Scheme.IsQuasiAffine.of_isImmersion (f ⁻¹ᵁ S.basicOpen r).ι
  of_basicOpenCover f s hs h := QuasiAffineHom.of_basicOpenCover f s hs h

instance QuasiAffineHom.hasAffineProperty :
    HasAffineProperty (@QuasiAffineHom : CategoryTheory.MorphismProperty Scheme.{u})
      (fun {X S : Scheme.{u}} (_ : X ⟶ S) ↦ X.IsQuasiAffine) where
  isLocal_affineProperty := QuasiAffineHom.affineTarget_isLocal
  eq_targetAffineLocally' := rfl

namespace Scheme

variable {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Flat base change of global functions, with the qcqs hypotheses supplied by
the quasi-affine morphism itself. -/
noncomputable def globalSectionsFlatBaseChangeIso_of_quasiAffine
    [IsAffine Z] [IsAffine Y] (hf : QuasiAffineHom f) [Flat g] :
    letI : Algebra Γ(Z, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    letI : Algebra Γ(Z, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
    CommRingCat.of (Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤)) ≅
      Γ(pullback f g, ⊤) := by
  letI : QuasiCompact f := hf.quasiCompact
  letI : AlgebraicGeometry.IsSeparated f := hf.isSeparated
  exact globalSectionsFlatBaseChangeIso f g

end Scheme

/-- Over an affine scheme, quasi-affineness of a morphism is exactly
quasi-affineness of its source. -/
theorem quasiAffineHom_iff_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] :
    QuasiAffineHom f ↔ X.IsQuasiAffine :=
  HasAffineProperty.iff_of_isAffine (P := @QuasiAffineHom) (f := f)

end AlgebraicGeometry
