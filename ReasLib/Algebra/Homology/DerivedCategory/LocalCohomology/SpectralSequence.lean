module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.SectionsWithSupport
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Composition
public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Existence
public import ReasLib.Algebra.Module.Injective.Torsion
public import ReasLib.Algebra.Module.Injective.Noetherian
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Spectral sequence for successive local cohomology

The supported-section spectral sequence requires that the first support functor send injectives
to objects right-acyclic for the second. This holds over Noetherian rings. Finite generation is
retained for comparison with the ideal-power-torsion model of Stacks tag `0BJA`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor.RightDerived

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- Reidentify the abutment of a realization for successive support functors with that for the
supremum ideal. Finite generation gives the comparison with ideal-power torsion; uniqueness of
the bounded-below right derived functor gives the abutment comparison.
This statement only transports an existing realization and asserts no unconditional existence. -/
theorem nonemptySpectralSequence_of_composite (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (K : DerivedCategory.Plus (ModuleCat A))
    (h : Nonempty (Grothendieck.canonical
      (ModuleCat.IdealPowerTorsion.sectionsWithSupport I)
      (ModuleCat.IdealPowerTorsion.sectionsWithSupport J) K)) :
    Nonempty
      (Grothendieck.SpectralSequence
        (ModuleCat.IdealPowerTorsion.sectionsWithSupport J)
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport I))
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport (I ⊔ J))) K) := sorry

/-- Successive supported-section functors admit a Grothendieck spectral sequence when `Γ_I`
sends injectives to bounded right-acyclic objects for `Γ_J`. The abutment is support in
`V(I ⊔ J)`. -/
theorem existsSpectralSequence_of_acyclic (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (hAcyclic : ∀ (M : ModuleCat A) [Injective M],
      Functor.RightAcyclic.Bounded (ModuleCat.IdealPowerTorsion.sectionsWithSupport J)
        ((ModuleCat.IdealPowerTorsion.sectionsWithSupport I).obj M))
    (K : DerivedCategory.Plus (ModuleCat A)) :
    Nonempty
      (Grothendieck.SpectralSequence
        (ModuleCat.IdealPowerTorsion.sectionsWithSupport J)
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport I))
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport (I ⊔ J))) K) := by
  exact nonemptySpectralSequence_of_composite I J hI hJ K
    (Grothendieck.nonempty
      (ModuleCat.IdealPowerTorsion.sectionsWithSupport I)
      (ModuleCat.IdealPowerTorsion.sectionsWithSupport J) hAcyclic K)

/-- Over a Noetherian ring, supported sections of an injective are injective
(Stacks `08XW`), hence right-acyclic for `Γ_J`. This is the module-level specialization of
the closed-support spectral sequence in Stacks `0BJC`. -/
theorem existsSpectralSequence [IsNoetherianRing A]
    (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (K : DerivedCategory.Plus (ModuleCat A)) :
    Nonempty
      (Grothendieck.SpectralSequence
        (ModuleCat.IdealPowerTorsion.sectionsWithSupport J)
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport I))
        (Bounded.functor
          (ModuleCat.IdealPowerTorsion.sectionsWithSupport (I ⊔ J))) K) := by
  apply existsSpectralSequence_of_acyclic I J hI hJ _ K
  intro M hM
  letI : Module.Injective A M := Module.injective_module_of_injective_object A M
  letI : Module.Injective A
      (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M) :=
    Module.Injective.sectionsWithSupport A M (PrimeSpectrum.zeroLocus (I : Set A))
  letI : Injective ((ModuleCat.IdealPowerTorsion.sectionsWithSupport I).obj M) :=
    Module.injective_object_of_injective_module A
      (Module.sectionsWithSupport (PrimeSpectrum.zeroLocus (I : Set A)) M)
  exact Functor.RightAcyclic.Bounded.of_injective
    (ModuleCat.IdealPowerTorsion.sectionsWithSupport J) _

end CategoryTheory.DerivedCategory.LocalCohomology
