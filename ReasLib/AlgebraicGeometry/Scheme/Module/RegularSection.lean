module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Stalk

/-!
# Affine criteria for regular structure-sheaf sections

This file characterizes regular global functions on schemes using all affine opens or one affine
open cover.
-/

@[expose] public section

open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A global function is regular when its multiplication map on the structure module
is a monomorphism. -/
abbrev IsRegularStructureSection (f : Γ(X, ⊤)) : Prop :=
  RingedSpace.IsRegularSection (SheafOfModules.unit X.toRingedSpace.ringCatSheaf)
    ((SheafOfModules.unit X.toRingedSpace.ringCatSheaf).unitHomEquiv
      (RingedSpace.globalSectionMul f (SheafOfModules.unit X.toRingedSpace.ringCatSheaf)))

/-- A nonzerodivisor on an affine open remains a nonzerodivisor in every stalk on it. -/
theorem isSMulRegular_germ_of_isAffineOpen
    (U : X.Opens) (hU : IsAffineOpen U) (r : Γ(X, U))
    (hr : IsSMulRegular Γ(X, U) r) (x : U) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x x.2 r) := by
  letI := X.presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  have hr' : r ∈ nonZeroDivisors Γ(X, U) :=
    isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hr, fun a b hab => hr (by simpa only [smul_eq_mul, mul_comm] using hab)⟩
  have h := IsLocalization.nonZeroDivisors_le_comap
    (S := X.presheaf.stalk x) (M := (hU.primeIdealOf x).asIdeal.primeCompl) hr'
  exact (isRegular_iff_mem_nonZeroDivisors.mpr h).left

/-- A global function on a scheme is a regular section of the structure module exactly when its
restriction is a nonzerodivisor on every affine open. -/
theorem isRegularStructureSection_iff_forall_affineOpen
    (f : Γ(X, ⊤)) :
    IsRegularStructureSection f ↔
      ∀ U : X.affineOpens,
        IsSMulRegular Γ(X, U)
          (X.presheaf.map (TopologicalSpace.Opens.leTop (U : X.Opens)).op f) := by
  constructor
  · intro h U
    exact (RingedSpace.isRegularStructureSection_iff_forall_isSMulRegular f).mp h U
  · intro h
    apply (RingedSpace.isRegularStructureSection_iff_stalkwise f).mpr
    intro x
    let i := X.affineOpenCover.idx x
    let U := (X.affineOpenCover.f i).opensRange
    have hx : x ∈ U := X.affineOpenCover.covers x
    have hU : IsAffineOpen U := isAffineOpen_opensRange (X.affineOpenCover.f i)
    have hr := isSMulRegular_germ_of_isAffineOpen U hU _ (h ⟨U, hU⟩) ⟨x, hx⟩
    simpa only [RingedSpace.germ_restrict_globalSection] using hr

/-- A global function restricts to a nonzerodivisor on every affine open exactly when it does so
on every member of some affine open cover indexed in the universe of `X`. -/
theorem forall_affineOpen_isSMulRegular_iff_exists_affineOpenCover
    (f : Γ(X, ⊤)) :
    (∀ U : X.affineOpens,
        IsSMulRegular Γ(X, U)
          (X.presheaf.map (TopologicalSpace.Opens.leTop (U : X.Opens)).op f)) ↔
      ∃ 𝒰 : X.AffineOpenCover.{u},
        ∀ i : 𝒰.I₀,
          IsSMulRegular Γ(X, (𝒰.f i).opensRange)
            (X.presheaf.map
              (TopologicalSpace.Opens.leTop ((𝒰.f i).opensRange)).op f) := by
  constructor
  · intro h
    refine ⟨X.affineOpenCover, fun i => ?_⟩
    exact h ⟨(X.affineOpenCover.f i).opensRange,
      isAffineOpen_opensRange (X.affineOpenCover.f i)⟩
  · rintro ⟨𝒰, h⟩
    apply (isRegularStructureSection_iff_forall_affineOpen f).mp
    apply (RingedSpace.isRegularStructureSection_iff_stalkwise f).mpr
    intro x
    let i := 𝒰.idx x
    have hx : x ∈ (𝒰.f i).opensRange := 𝒰.covers x
    have hr := isSMulRegular_germ_of_isAffineOpen (𝒰.f i).opensRange
      (isAffineOpen_opensRange (𝒰.f i)) _ (h i) ⟨x, hx⟩
    simpa only [RingedSpace.germ_restrict_globalSection] using hr

end AlgebraicGeometry.Scheme
