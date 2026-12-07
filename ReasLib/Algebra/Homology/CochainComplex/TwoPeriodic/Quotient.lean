module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
public import ReasLib.LinearAlgebra.Quotient.Map
public import ReasLib.RingTheory.Module.Support.FiniteLength
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.FinCases

/-!
# Two-Periodic Complexes on Quotients by Composite Ranges

This file constructs the two-periodic complex induced by two endomorphisms on the quotient by
the range of their composite.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The range of `φ.comp ψ` is stable under `φ` when the two composite ranges agree. -/
theorem ofQuotientComp_le_comap_phi (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (φ.comp ψ).range ≤ (φ.comp ψ).range.comap φ := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  have hy : φ (ψ y) ∈ (ψ.comp φ).range := by
    rw [← hRange]
    exact ⟨y, rfl⟩
  rcases hy with ⟨z, hz⟩
  refine ⟨φ z, ?_⟩
  simpa only [LinearMap.comp_apply] using (congrArg φ hz.symm).symm

/-- The range of `φ.comp ψ` is stable under `ψ` when the two composite ranges agree. -/
theorem ofQuotientComp_le_comap_psi (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (φ.comp ψ).range ≤ (φ.comp ψ).range.comap ψ := by
  intro x hx
  change ψ x ∈ (φ.comp ψ).range
  rcases hx with ⟨y, rfl⟩
  have hy : ψ (φ (ψ y)) ∈ (ψ.comp φ).range := ⟨ψ y, rfl⟩
  rw [← hRange] at hy
  rcases hy with ⟨z, hz⟩
  exact ⟨z, hz⟩

/-- The maps induced by `φ` and `ψ` on the quotient by `range (φ.comp ψ)` compose to zero. -/
theorem ofQuotientComp_d₀_d₁ (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range φ
      (ofQuotientComp_le_comap_phi φ ψ hRange)) ≫
        ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range ψ
          (ofQuotientComp_le_comap_psi φ ψ hRange)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro qx
  refine Quotient.inductionOn qx ?_
  intro x
  change Submodule.Quotient.mk (ψ (φ x)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rw [hRange]
  exact ⟨x, rfl⟩

/-- The maps induced by `ψ` and `φ` on the quotient by `range (φ.comp ψ)` compose to zero. -/
theorem ofQuotientComp_d₁_d₀ (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range ψ
      (ofQuotientComp_le_comap_psi φ ψ hRange)) ≫
        ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range φ
          (ofQuotientComp_le_comap_phi φ ψ hRange)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro qx
  refine Quotient.inductionOn qx ?_
  intro x
  change Submodule.Quotient.mk (φ (ψ x)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

/-- The two-periodic endomorphism complex induced by `φ` and `ψ` on
`M ⧸ range (φ.comp ψ)`. -/
def ofQuotientComp (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    TwoPeriodicEndomorphism (ModuleCat R) where
  X := ModuleCat.of R (M ⧸ (φ.comp ψ).range)
  d₀ := ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range φ
    (ofQuotientComp_le_comap_phi φ ψ hRange))
  d₁ := ModuleCat.ofHom ((φ.comp ψ).range.mapQ (φ.comp ψ).range ψ
    (ofQuotientComp_le_comap_psi φ ψ hRange))
  d₀_d₁ := ofQuotientComp_d₀_d₁ φ ψ hRange
  d₁_d₀ := ofQuotientComp_d₁_d₀ φ ψ hRange

/-- The object underlying `ofQuotientComp φ ψ hRange` is the quotient by
`range (φ.comp ψ)`. -/
@[simp]
theorem ofQuotientComp_X (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (ofQuotientComp φ ψ hRange).X = ModuleCat.of R (M ⧸ (φ.comp ψ).range) := rfl

/-- On quotient representatives, the degree-zero differential of `ofQuotientComp` is `φ`. -/
@[simp]
theorem ofQuotientComp_d₀_apply_mk (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) (x : M) :
    (ofQuotientComp φ ψ hRange).d₀.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (φ x) := rfl

/-- On quotient representatives, the degree-one differential of `ofQuotientComp` is `ψ`. -/
@[simp]
theorem ofQuotientComp_d₁_apply_mk (φ ψ : Module.End R M)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) (x : M) :
    (ofQuotientComp φ ψ hRange).d₁.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ψ x) := rfl

/-- Injectivity of `φ` identifies the image of the induced `ψ` with the kernel of the
induced `φ`. -/
theorem ofQuotientComp_range_d₁_eq_ker_d₀ (φ ψ : Module.End R M)
    (hφ : Function.Injective φ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (ofQuotientComp φ ψ hRange).d₁.hom.range =
      (ofQuotientComp φ ψ hRange).d₀.hom.ker := by
  change ((φ.comp ψ).range.mapQ (φ.comp ψ).range ψ
    (ofQuotientComp_le_comap_psi φ ψ hRange)).range =
    ((φ.comp ψ).range.mapQ (φ.comp ψ).range φ
      (ofQuotientComp_le_comap_phi φ ψ hRange)).ker
  rw [Submodule.range_mapQ, Submodule.ker_mapQ]
  suffices ψ.range = ((φ.comp ψ).range).comap φ by rw [this]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hφ hy⟩

/-- Injectivity of `ψ` identifies the image of the induced `φ` with the kernel of the
induced `ψ`. -/
theorem ofQuotientComp_range_d₀_eq_ker_d₁ (φ ψ : Module.End R M)
    (hψ : Function.Injective ψ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (ofQuotientComp φ ψ hRange).d₀.hom.range =
      (ofQuotientComp φ ψ hRange).d₁.hom.ker := by
  change ((φ.comp ψ).range.mapQ (φ.comp ψ).range φ
    (ofQuotientComp_le_comap_phi φ ψ hRange)).range =
    ((φ.comp ψ).range.mapQ (φ.comp ψ).range ψ
      (ofQuotientComp_le_comap_psi φ ψ hRange)).ker
  rw [Submodule.range_mapQ, Submodule.ker_mapQ]
  suffices φ.range = ((φ.comp ψ).range).comap ψ by rw [this]
  rw [hRange]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hψ hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity of both endomorphisms makes the quotient two-periodic complex acyclic. -/
theorem ofQuotientComp_acyclic_of_injective (φ ψ : Module.End R M)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range) :
    (ofQuotientComp φ ψ hRange).toCochainComplex.Acyclic := by
  intro i
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · apply (HomologicalComplex.exactAt_iff'
      (ofQuotientComp φ ψ hRange).toCochainComplex (1 : ZMod 2) 0 1
      (ComplexShape.prev_eq' (ComplexShape.up (ZMod 2)) (by decide))
      (ComplexShape.next_eq' (ComplexShape.up (ZMod 2)) (by decide))).2
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    simpa [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      toCochainComplex, CochainComplex.of.d, ofQuotientComp,
      show (1 : ZMod 2) + 1 = 0 by decide]
      using ofQuotientComp_range_d₁_eq_ker_d₀ φ ψ hφ hRange
  · apply (HomologicalComplex.exactAt_iff'
      (ofQuotientComp φ ψ hRange).toCochainComplex (0 : ZMod 2) 1 0
      (ComplexShape.prev_eq' (ComplexShape.up (ZMod 2)) (by decide))
      (ComplexShape.next_eq' (ComplexShape.up (ZMod 2)) (by decide))).2
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    simpa [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      toCochainComplex, CochainComplex.of.d, ofQuotientComp,
      show (1 : ZMod 2) + 1 = 0 by decide]
      using ofQuotientComp_range_d₀_eq_ker_d₁ φ ψ hψ hRange

/-- Over a Noetherian local ring, the dimension-one hypotheses make the quotient by the
composite range a finite-length module. -/
theorem quotientComp_isFiniteLength {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {N : Type v} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (φ ψ : Module.End A N) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range)
    (hdim : Module.supportDim A N = 1) :
    IsFiniteLength A (N ⧸ (φ.comp ψ).range) := sorry

/-- Under the finite dimension-one local hypotheses, the quotient by the composite range has
module length strictly below `⊤`. -/
theorem quotientComp_length_lt_top {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (φ ψ : Module.End A M) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range)
    (hdim : Module.supportDim A M = 1) :
    Module.length A (M ⧸ (φ.comp ψ).range) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  apply Module.length_ne_top_iff.mpr
  exact quotientComp_isFiniteLength φ ψ hφ hψ hRange hdim

/-- Under the finite dimension-one local hypotheses, the quotient complex induced by two
injective endomorphisms with equal composite ranges is acyclic. -/
theorem quotientComp_acyclic {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (φ ψ : Module.End A M) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hRange : (φ.comp ψ).range = (ψ.comp φ).range)
    (hdim : Module.supportDim A M = 1) :
    (ofQuotientComp φ ψ hRange).toCochainComplex.Acyclic := by
  exact ofQuotientComp_acyclic_of_injective φ ψ hφ hψ hRange

end CategoryTheory.TwoPeriodicEndomorphism
