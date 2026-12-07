module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Projective
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.FlatBaseChange
public import ReasLib.RingTheory.PicardGroup.Invertible
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Localization.Free

@[expose] public section

/-!
# Invertibility of determinant submodules

The exterior-algebra annihilator is the canonical determinant-line owner. For a finite
projective module it is a tensor-invertible module, so downstream code can use the standard
`Module.Invertible` API without rebuilding a local determinant proof.

@stack 0FJA
-/

noncomputable section

universe u v

namespace Module.Determinant

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The annihilator determinant of a finite projective module is locally free of rank one. -/
theorem finiteLocallyFreeOfRank_one [Module.Finite R M] [Module.Projective R M] :
    Module.FiniteLocallyFreeOfRank R (submodule R M) 1 := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let s : Set R := {r | Module.Free (Localization.Away r) (LocalizedModule.Away r M)}
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) h
    letI := hP
    letI : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      Module.free_of_flat_of_isLocalRing
    obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P)
    exact hr (hle (Ideal.subset_span (show r ∈ s from hfree)))
  refine ⟨s, hs, fun r hr ↦ ?_⟩
  let A := Localization.Away r
  let N := LocalizedModule.Away r M
  let f := LocalizedModule.mkLinearMap (Submonoid.powers r) M
  letI : Algebra R (ExteriorAlgebra A N) :=
    Algebra.compHom (ExteriorAlgebra A N) (algebraMap R A)
  letI : IsScalarTower R A (ExteriorAlgebra A N) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : Module.Free A N := hr
  let d := determinantLocalizationMap (A := A) (Submonoid.powers r) f
  letI := determinantLocalizationMap_isLocalizedModule (A := A) (Submonoid.powers r) f
  let e : LocalizedModule.Away r (submodule R M) ≃ₗ[A] submodule A N :=
    (IsLocalizedModule.iso (Submonoid.powers r) d).extendScalarsOfIsLocalization
      (Submonoid.powers r) A
  have he : Nonempty (submodule A N ≃ₗ[A] A) := by
    cases subsingleton_or_nontrivial A with
    | inl h =>
      letI := h
      letI := Module.subsingleton A (submodule A N)
      exact ⟨LinearEquiv.ofSubsingleton (R := A) (submodule A N) A⟩
    | inr h =>
      letI := h
      exact ⟨basisEquiv (Module.finBasis A N)⟩
  obtain ⟨e'⟩ := he
  exact ⟨e ≪≫ₗ e' ≪≫ₗ (LinearEquiv.funUnique (Fin 1) A A).symm⟩

/-- Remark 15.119.1: the determinant submodule of a finite projective module is invertible. -/
@[stacks 0FJA "finite-projective determinant line is invertible"]
instance instInvertible [Module.Finite R M] [Module.Projective R M] :
    Module.Invertible R (submodule R M) := by
  letI := finiteLocallyFreeOfRank_one (R := R) (M := M)
  exact Module.Invertible.of_finiteLocallyFreeOfRank_one

/-- Bijectivity of the specified evaluation pairing, with no choice of a tensor inverse. -/
theorem contractLeft_bijective [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (contractLeft R (submodule R M)) :=
  Module.Invertible.bijective

end Module.Determinant

end
