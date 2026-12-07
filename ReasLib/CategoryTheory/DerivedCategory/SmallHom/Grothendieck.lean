module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.DerivedCategory.SmallHom

@[expose] public section

/-!
# Small Hom Types for Grothendieck Derived Categories

K-injective replacements make the localization of the homotopy category locally small.  The
core statement only asks for replacements; the Grothendieck specialization obtains them from the
reusable functorial-resolution owner.
-/

open CategoryTheory.Localization
open ComplexShape

universe w v u

namespace CategoryTheory.DerivedCategory.HomotopyLocalizedHom

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- K-injective replacements of all cochain complexes make every localized Hom type in the
homotopy category `w`-small. -/
theorem of_replacements [LocallySmall.{w} A]
    (replacement : ∀ L : CochainComplex A ℤ,
      ∃ (I : CochainComplex A ℤ) (_ : I.IsKInjective) (f : L ⟶ I), QuasiIso f)
    (K L : HomotopyCategory A (up ℤ)) :
    HasSmallLocalizedHom.{w} (HomotopyCategory.quasiIso A (up ℤ)) K L := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  letI := HasDerivedCategory.standard A
  letI := LocalizedHom.of_replacement K L (replacement L)
  letI : Small.{w} (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :=
    small_of_hasSmallLocalizedHom (HomologicalComplex.quasiIso A (up ℤ))
      DerivedCategory.Q K L
  rw [hasSmallLocalizedHom_iff _ (DerivedCategory.Qh (C := A))]
  exact small_map (Iso.homCongr ((DerivedCategory.quotientCompQhIso A).app K)
    ((DerivedCategory.quotientCompQhIso A).app L))

/-- A functorial K-injective resolution supplies small localized Hom types in the homotopy
category. -/
theorem of_functorialResolution [LocallySmall.{w} A]
    (R : CochainComplex.KInjectiveResolution.Functorial A)
    (K L : HomotopyCategory A (up ℤ)) :
    HasSmallLocalizedHom.{w} (HomotopyCategory.quasiIso A (up ℤ)) K L := by
  exact of_replacements (fun M ↦
    ⟨R.toFunctor.obj M, R.isKInjective M, R.ι.app M, R.quasiIso_app M⟩) K L

/-- Remark 19.13.3: the derived localization of a Grothendieck abelian category has small Hom
types. -/
@[stacks 079Q]
theorem of_grothendieck [IsGrothendieckAbelian.{w} A]
    (K L : HomotopyCategory A (up ℤ)) :
    HasSmallLocalizedHom.{w} (HomotopyCategory.quasiIso A (up ℤ)) K L := by
  -- Eliminate the existing existence certificate only into this smallness proposition;
  -- no resolution functor is selected as public data.
  obtain ⟨R⟩ := CochainComplex.KInjectiveResolution.Functorial.nonempty (C := A)
  exact of_functorialResolution R K L

end CategoryTheory.DerivedCategory.HomotopyLocalizedHom
