module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso

/-!
# Quasi-isomorphisms for enriched cochain homotopy categories

This leaf transports Mathlib's canonical cochain quasi-isomorphisms across the enriched-to-ordinary
homotopy comparison.  Its calculus and saturation facts are reusable without importing the
derived-category comparison itself.
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]

/-- Quasi-isomorphisms in the explicit `R`-linear cochain homotopy category are the inverse
image of Mathlib's canonical cochain quasi-isomorphisms. -/
@[stacks 09KX "enriched cochain quasi-isomorphisms over a linear base ring"]
abbrev quasiIso :
    MorphismProperty (DifferentialGradedCategory.K R (CochainComplex A ℤ)) :=
  (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage
    (toMathlib (R := R) (C := A))

private theorem toMathlib_fromMathlib_map
    {X Y : HomotopyCategory A (ComplexShape.up ℤ)} (f : X ⟶ Y) :
    (toMathlib (R := R)).map ((fromMathlib (R := R)).map f) = f := by
  change (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
    (CochainComplex.HomComplex.Cocycle.homOf
      (CochainComplex.HomComplex.Cocycle.ofHom f.out)) = f
  simp

/-- Explicit `R`-linear enriched cochain quasi-isomorphisms admit a left calculus of fractions. -/
@[stacks 09KX "left calculus for enriched cochain quasi-isomorphisms over a linear base ring"]
def quasiIsoHasLeftCalculus :
    (quasiIso (R := R) (A := A)).HasLeftCalculusOfFractions where
  comp_mem f g hf hg := by
    change HomotopyCategory.quasiIso A _ ((toMathlib (R := R)).map (f ≫ g))
    rw [Functor.map_comp]
    exact (HomotopyCategory.quasiIso A _).comp_mem _ _ hf hg
  exists_leftFraction X Y φ := by
    letI : (toMathlib (R := R) (C := A)).Faithful :=
      inferInstanceAs (equivalence (R := R) (C := A)).functor.Faithful
    obtain ⟨ψ, hψ⟩ :=
      (MorphismProperty.RightFraction.mk ((toMathlib (R := R)).map φ.s) φ.hs
        ((toMathlib (R := R)).map φ.f) :
          (HomotopyCategory.quasiIso A _).RightFraction _ _).exists_leftFraction
    refine ⟨{ Y' := (fromMathlib (R := R)).obj ψ.Y'
              f := (fromMathlib (R := R)).map ψ.f
              s := (fromMathlib (R := R)).map ψ.s
              hs := ?_ }, ?_⟩
    · change HomotopyCategory.quasiIso A _
        ((toMathlib (R := R)).map ((fromMathlib (R := R)).map ψ.s))
      rw [toMathlib_fromMathlib_map]
      exact ψ.hs
    · apply (toMathlib (R := R)).map_injective
      simp only [Functor.map_comp]
      erw [toMathlib_fromMathlib_map, toMathlib_fromMathlib_map]
      exact hψ
  ext X' X Y f₁ f₂ s hs h := by
    letI : (toMathlib (R := R) (C := A)).Faithful :=
      inferInstanceAs (equivalence (R := R) (C := A)).functor.Faithful
    obtain ⟨Z, t, ht, heq⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
      (W := HomotopyCategory.quasiIso A _) ((toMathlib (R := R)).map f₁)
      ((toMathlib (R := R)).map f₂) ((toMathlib (R := R)).map s) hs
      (by simpa only [Functor.map_comp] using (toMathlib (R := R)).congr_map h)
    refine ⟨(fromMathlib (R := R)).obj Z, (fromMathlib (R := R)).map t, ?_, ?_⟩
    · change HomotopyCategory.quasiIso A _
        ((toMathlib (R := R)).map ((fromMathlib (R := R)).map t))
      rw [toMathlib_fromMathlib_map]
      exact ht
    · apply (toMathlib (R := R)).map_injective
      simp only [Functor.map_comp]
      erw [toMathlib_fromMathlib_map]
      exact heq

/-- Explicit `R`-linear enriched cochain quasi-isomorphisms admit a right calculus of fractions. -/
@[stacks 09KX "right calculus for enriched cochain quasi-isomorphisms over a linear base ring"]
def quasiIsoHasRightCalculus :
    (quasiIso (R := R) (A := A)).HasRightCalculusOfFractions where
  comp_mem f g hf hg := by
    change HomotopyCategory.quasiIso A _ ((toMathlib (R := R)).map (f ≫ g))
    rw [Functor.map_comp]
    exact (HomotopyCategory.quasiIso A _).comp_mem _ _ hf hg
  exists_rightFraction X Y φ := by
    letI : (toMathlib (R := R) (C := A)).Faithful :=
      inferInstanceAs (equivalence (R := R) (C := A)).functor.Faithful
    obtain ⟨ψ, hψ⟩ :=
      (MorphismProperty.LeftFraction.mk ((toMathlib (R := R)).map φ.f)
        ((toMathlib (R := R)).map φ.s) φ.hs :
          (HomotopyCategory.quasiIso A _).LeftFraction _ _).exists_rightFraction
    refine ⟨{ X' := (fromMathlib (R := R)).obj ψ.X'
              s := (fromMathlib (R := R)).map ψ.s
              hs := ?_
              f := (fromMathlib (R := R)).map ψ.f }, ?_⟩
    · change HomotopyCategory.quasiIso A _
        ((toMathlib (R := R)).map ((fromMathlib (R := R)).map ψ.s))
      rw [toMathlib_fromMathlib_map]
      exact ψ.hs
    · apply (toMathlib (R := R)).map_injective
      simp only [Functor.map_comp]
      erw [toMathlib_fromMathlib_map, toMathlib_fromMathlib_map]
      exact hψ
  ext X Y Y' f₁ f₂ s hs h := by
    letI : (toMathlib (R := R) (C := A)).Faithful :=
      inferInstanceAs (equivalence (R := R) (C := A)).functor.Faithful
    obtain ⟨Z, t, ht, heq⟩ := MorphismProperty.HasRightCalculusOfFractions.ext
      (W := HomotopyCategory.quasiIso A _) ((toMathlib (R := R)).map f₁)
      ((toMathlib (R := R)).map f₂) ((toMathlib (R := R)).map s) hs
      (by simpa only [Functor.map_comp] using (toMathlib (R := R)).congr_map h)
    refine ⟨(fromMathlib (R := R)).obj Z, (fromMathlib (R := R)).map t, ?_, ?_⟩
    · change HomotopyCategory.quasiIso A _
        ((toMathlib (R := R)).map ((fromMathlib (R := R)).map t))
      rw [toMathlib_fromMathlib_map]
      exact ht
    · apply (toMathlib (R := R)).map_injective
      simp only [Functor.map_comp]
      erw [toMathlib_fromMathlib_map]
      exact heq

namespace QuasiIso

/-- Explicit `R`-linear enriched cochain quasi-isomorphisms form a saturated multiplicative
system. -/
@[stacks 09KX "saturation of enriched cochain quasi-isomorphisms over a linear base ring"]
def isSaturatedMultiplicativeSystem :
    (quasiIso (R := R) (A := A)).IsSaturatedMultiplicativeSystem where
  toHasLeftCalculusOfFractions := quasiIsoHasLeftCalculus
  toHasRightCalculusOfFractions := quasiIsoHasRightCalculus
  toHasSaturationAxiom := ⟨fun f g h hfg hgh n ↦ by
    let H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n
    haveI : IsIso (H.map ((toMathlib (R := R)).map f) ≫
        H.map ((toMathlib (R := R)).map g)) := by
      simpa only [H, Functor.map_comp] using hfg n
    haveI : IsIso (H.map ((toMathlib (R := R)).map g) ≫
        H.map ((toMathlib (R := R)).map h)) := by
      simpa only [H, Functor.map_comp] using hgh n
    haveI : Epi (H.map ((toMathlib (R := R)).map g)) :=
      epi_of_epi (H.map ((toMathlib (R := R)).map f)) (H.map ((toMathlib (R := R)).map g))
    haveI : Mono (H.map ((toMathlib (R := R)).map g)) :=
      mono_of_mono (H.map ((toMathlib (R := R)).map g)) (H.map ((toMathlib (R := R)).map h))
    exact isIso_of_mono_of_epi (H.map ((toMathlib (R := R)).map g))⟩

end QuasiIso

end CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Integral specialization of the explicit-base-ring enriched quasi-isomorphism property. -/
@[stacks 09KX "integral enriched cochain quasi-isomorphisms"]
abbrev quasiIso :
    MorphismProperty (DifferentialGradedCategory.K ℤ (CochainComplex A ℤ)) :=
  Over.quasiIso (R := ℤ) (A := A)

/-- Compatibility name for the integral left-calculus instance; the generic owner supplies it. -/
@[stacks 09KX "integral left calculus for enriched cochain quasi-isomorphisms"]
abbrev quasiIsoHasLeftCalculus :
    (quasiIso (A := A)).HasLeftCalculusOfFractions :=
  Over.quasiIsoHasLeftCalculus (R := ℤ) (A := A)

/-- Compatibility name for the integral right-calculus instance; the generic owner supplies it. -/
@[stacks 09KX "integral right calculus for enriched cochain quasi-isomorphisms"]
abbrev quasiIsoHasRightCalculus :
    (quasiIso (A := A)).HasRightCalculusOfFractions :=
  Over.quasiIsoHasRightCalculus (R := ℤ) (A := A)

namespace QuasiIso

/-- Compatibility name for saturation of the integral enriched quasi-isomorphism property. -/
@[stacks 09KX "integral saturation of enriched cochain quasi-isomorphisms"]
abbrev isSaturatedMultiplicativeSystem :
    (quasiIso (A := A)).IsSaturatedMultiplicativeSystem :=
  Over.QuasiIso.isSaturatedMultiplicativeSystem (R := ℤ) (A := A)

end QuasiIso

end CategoryTheory.CochainComplex.Enriched
