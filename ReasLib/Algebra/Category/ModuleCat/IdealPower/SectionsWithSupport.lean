module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.Torsion
public import ReasLib.RingTheory.Module.SectionsWithSupport
public import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Sections with support in an ideal

The supported-section functor is defined directly by the element-support condition. For a
finitely generated ideal it is canonically identified with the primary-component functor used
for ideal-power torsion; for an arbitrary ideal those constructions need not agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

variable {A : Type u} [CommRing A]

/-- The ideal-power-torsion coreflector followed by inclusion. -/
noncomputable abbrev idealPowerTorsionSections (I : Ideal A) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  coreflector I ⋙ inclusion I

/-- The ideal-power-torsion functor has the primary component as its underlying object. -/
theorem idealPowerTorsionSections_obj (I : Ideal A) (M : ModuleCat A) :
    (idealPowerTorsionSections I).obj M = ModuleCat.of A (I.primaryComponent M) := rfl

/-- The linear map induced on supported sections by an ambient module map. -/
def sectionsWithSupportMap (I : Ideal A) {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    ModuleCat.of A
        (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M) ⟶
      ModuleCat.of A
        (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) N) :=
  ModuleCat.ofHom <| LinearMap.codRestrict
    (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) N)
      (f.hom.comp (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M).subtype)
    (fun m => Module.sectionsWithSupport_map_le
      (PrimeSpectrum.zeroLocus (I : Set A)) f.hom
      ⟨m, m.property, rfl⟩)

/-- Sections supported on the zero locus of `I`, viewed as an endofunctor of `A`-modules. -/
noncomputable def sectionsWithSupport (I : Ideal A) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M)
  map f := sectionsWithSupportMap I f
  map_id M := by
    ext m
    simp [sectionsWithSupportMap]
  map_comp f g := by
    ext m
    simp [sectionsWithSupportMap]

/-- The module underlying sections with support is the supported-section submodule. -/
theorem sectionsWithSupport_obj (I : Ideal A) (M : ModuleCat A) :
    (sectionsWithSupport I).obj M =
      ModuleCat.of A (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M) := rfl

/-- For a finitely generated ideal, ideal-power torsion is exactly the submodule of
sections supported on its zero locus. Finite generation supplies a uniform exponent. -/
theorem primaryComponent_eq_sectionsWithSupport (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) :
    I.primaryComponent M = Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M := by
  ext m
  rw [Ideal.primaryComponent_mem, Module.mem_sectionsWithSupport_iff,
    Module.elementSupport, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  simp only [Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  constructor
  · rintro ⟨n, hn⟩ r hr
    exact ⟨n, (Submodule.mem_annihilator_span_singleton _ _).mpr
      (hn (r ^ n) (Ideal.pow_mem_pow hr n))⟩
  · intro h
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hI
    exact ⟨n, fun r hr => (Submodule.mem_annihilator_span_singleton _ _).mp (hn hr)⟩

/-- The canonical comparison with sections defined by element support is the identity on
underlying elements, in both directions. -/
def sectionsWithSupportEquiv (I : Ideal A) (hI : I.FG) (M : ModuleCat A) :
    (idealPowerTorsionSections I).obj M ≃ₗ[A]
      Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M where
  toFun m := ⟨m.1, by
    rw [← primaryComponent_eq_sectionsWithSupport I hI M]
    exact m.property⟩
  invFun m := ⟨m.1, by
    rw [primaryComponent_eq_sectionsWithSupport I hI M]
    exact m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sectionsWithSupportEquiv_apply_coe (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (m : (idealPowerTorsionSections I).obj M) :
    (sectionsWithSupportEquiv I hI M m : M) = m.1 := rfl

@[simp]
theorem sectionsWithSupportEquiv_symm_apply_coe (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (m : Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M) :
    ((sectionsWithSupportEquiv I hI M).symm m).1 = (m : M) := rfl

/-- Sections with support form an additive functor. -/
instance sectionsWithSupportAdditive (I : Ideal A) :
    (sectionsWithSupport I).Additive := sorry

/-- Sections with support preserve finite limits. -/
instance sectionsWithSupportPreservesFiniteLimits (I : Ideal A) :
    PreservesFiniteLimits (sectionsWithSupport I) := sorry

end CategoryTheory.ModuleCat.IdealPowerTorsion
