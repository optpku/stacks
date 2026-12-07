module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Localization.SmallHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Small Hom types in a derived localization

This leaf records the reusable smallness interface for the localization of
cochain complexes at quasi-isomorphisms.  The primitive owner remains
`Localization.HasSmallLocalizedHom`; the declarations below only expose the
K-injective computation and its two transport layers.
-/

open CategoryTheory
open CategoryTheory.Localization
open ComplexShape

universe w v u

namespace CategoryTheory.DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/- The proof of this statement uses the standard localization model, but the
   public interface intentionally needs no chosen `HasDerivedCategory` instance. -/
/-- A K-injective target computes the localized Hom type through the homotopy
category, hence that Hom type is `w`-small whenever `𝒜` is `w`-locally small. -/
@[stacks 09PA]
theorem LocalizedHom.of_kInjective
    [LocallySmall.{w} 𝒜] (K I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    HasSmallLocalizedHom.{w}
      (HomologicalComplex.quasiIso 𝒜 (up ℤ)) K I := by
  letI := HasDerivedCategory.standard 𝒜
  -- Chain maps embed into the coefficient-sized family of their degreewise maps.
  haveI : Small.{w} (K ⟶ I) :=
    small_of_injective (f := fun f : K ⟶ I ↦ f.f) (by
      intro f g h
      exact HomologicalComplex.Hom.ext h)
  haveI : Small.{w}
      ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj K ⟶
        (HomotopyCategory.quotient 𝒜 (up ℤ)).obj I) :=
    small_of_surjective (HomotopyCategory.quotient 𝒜 (up ℤ)).map_surjective
  -- K-injectivity makes the homotopy-to-derived map surjective (in fact bijective).
  haveI : Small.{w}
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj K) ⟶
        DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj I)) :=
    small_of_surjective (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj K) I).surjective
  rw [hasSmallLocalizedHom_iff _ (DerivedCategory.Q (C := 𝒜))]
  exact small_map (β :=
    (DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj K) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj I)))
    (Iso.homCongr ((DerivedCategory.quotientCompQhIso 𝒜).app K).symm
      ((DerivedCategory.quotientCompQhIso 𝒜).app I).symm)

/-- Smallness of localized morphisms is transported across a quasi-isomorphism
from an arbitrary target to a K-injective target. -/
@[stacks 09PA]
theorem LocalizedHom.of_quasiIso
    [LocallySmall.{w} 𝒜] (K : CochainComplex 𝒜 ℤ)
    {L I : CochainComplex 𝒜 ℤ} [I.IsKInjective] (f : L ⟶ I)
    (hf : QuasiIso f) :
    HasSmallLocalizedHom.{w}
      (HomologicalComplex.quasiIso 𝒜 (up ℤ)) K L := by
  exact (hasSmallLocalizedHom_iff_target
    (HomologicalComplex.quasiIso 𝒜 (up ℤ)) K f hf).mpr
      (LocalizedHom.of_kInjective K I)

/-- If a target admits a quasi-isomorphism to a K-injective replacement, then
all localized morphisms into that target form a `w`-small type. -/
@[stacks 09PA]
theorem LocalizedHom.of_replacement
    [LocallySmall.{w} 𝒜] (K L : CochainComplex 𝒜 ℤ)
    (hL : ∃ (I : CochainComplex 𝒜 ℤ) (_ : I.IsKInjective) (f : L ⟶ I),
      QuasiIso f) :
    HasSmallLocalizedHom.{w}
      (HomologicalComplex.quasiIso 𝒜 (up ℤ)) K L := by
  obtain ⟨I, hI, f, hf⟩ := hL
  letI := hI
  exact LocalizedHom.of_quasiIso K f hf

end CategoryTheory.DerivedCategory
