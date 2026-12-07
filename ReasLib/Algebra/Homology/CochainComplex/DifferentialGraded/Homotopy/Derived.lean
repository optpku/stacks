module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Additive
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.QuasiIso

/-!
# Derived localization of enriched cochain homotopy categories

This leaf composes the enriched-to-ordinary homotopy comparison with Mathlib's derived
localization.  The quasi-isomorphism system itself is owned by `Homotopy.QuasiIso`.
-/

@[expose] public section

noncomputable section

universe r u v w

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]
variable [HasDerivedCategory.{w} A]

/-- The canonical functor from the explicit `R`-linear cochain homotopy category to Mathlib's
derived category. -/
@[stacks 09KX "derived localization over a linear base ring"]
abbrev derivedQ :
    DifferentialGradedCategory.K R (CochainComplex A ℤ) ⥤ DerivedCategory.{w} A :=
  toMathlib (R := R) ⋙ DerivedCategory.Qh

/-- The enriched-to-derived localization is additive, by the additive cochain homotopy
comparison followed by Mathlib's additive localization. -/
noncomputable instance derivedQ_additive :
    (derivedQ (R := R) (A := A)).Additive := by
  change (toMathlib (R := R) (C := A) ⋙ DerivedCategory.Qh).Additive
  infer_instance

/-- The enriched-to-derived localization is `R`-linear over the coefficient ring. -/
@[stacks 09KX "linearity of the enriched derived localization"]
noncomputable instance derivedQ_linear :
    (derivedQ (R := R) (A := A)).Linear R := by
  change (toMathlib (R := R) (C := A) ⋙ DerivedCategory.Qh).Linear R
  infer_instance

omit [HasDerivedCategory.{w} A] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A quasi-isomorphism between K-injective complexes is already invertible in the enriched
homotopy category. This only concerns maps between resolving objects. -/
theorem isIso_of_quasiIso_of_kInjective
    {X Y : DifferentialGradedCategory.K R (CochainComplex A ℤ)}
    [X.obj.IsKInjective] [Y.obj.IsKInjective] (f : X ⟶ Y)
    (hf : quasiIso (R := R) (A := A) f) : IsIso f := by
  let E := equivalence (R := R) (C := A)
  letI : (toMathlib (R := R) (C := A)).IsEquivalence := E.isEquivalence_functor
  suffices h : IsIso ((toMathlib (R := R) (C := A)).map f) by
    letI := h
    exact isIso_of_reflects_iso f (toMathlib (R := R) (C := A))
  revert hf
  refine Quotient.inductionOn f ?_
  intro a ha
  haveI : QuasiIso (toHom (R := R) a) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp ha
  have h := (_root_.CochainComplex.IsKInjective.quasiIso_iff
    (toHom (R := R) a)).mp inferInstance
  rw [← HomotopyCategory.inverseImage_quotient_isomorphisms] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Derived localization is fully faithful on morphisms into an actual K-injective complex. -/
theorem derivedQ_map_bijective_to_kInjective
    (X Y : DifferentialGradedCategory.K R (CochainComplex A ℤ)) [Y.obj.IsKInjective] :
    Function.Bijective ((derivedQ (R := R) (A := A)).map : (X ⟶ Y) → _) := by
  let F := toMathlib (R := R) (C := A)
  let E := equivalence (R := R) (C := A)
  letI : F.IsEquivalence := E.isEquivalence_functor
  exact (_root_.CochainComplex.IsKInjective.Qh_map_bijective (F.obj X) Y.obj).comp
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y)

/-- The explicit `R`-linear enriched homotopy presentation of a complex has the canonical image
of that complex in the derived category. -/
@[stacks 09KX "enriched localization object comparison over a linear base ring"]
noncomputable def derivedQObjIso (K : CochainComplex A ℤ) :
    (derivedQ (R := R) (A := A)).obj
        (⟨K⟩ : DifferentialGradedCategory.K R (CochainComplex A ℤ)) ≅
      DerivedCategory.Q.obj K :=
  (DerivedCategory.quotientCompQhIso A).app K

/-- The explicit `R`-linear enriched-to-derived functor localizes at enriched cochain
quasi-isomorphisms. -/
@[stacks 09KX "enriched cochain derived localization over a linear base ring"]
instance derivedQIsLocalization :
    (derivedQ (R := R) (A := A)).IsLocalization (quasiIso (R := R) (A := A)) := by
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let E := equivalence (R := R) (C := A)
  letI : (toMathlib (R := R) (C := A)).IsEquivalence := E.isEquivalence_functor
  let Φ : LocalizerMorphism (quasiIso (R := R) (A := A)) W :=
    { functor := toMathlib (R := R) (C := A)
      map := fun _ _ _ h ↦ h }
  haveI : Φ.IsLocalizedEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.of_equivalence Φ (by
      change W ≤ (W.inverseImage (toMathlib (R := R) (C := A))).map
        (toMathlib (R := R) (C := A))
      rw [MorphismProperty.map_inverseImage_eq_of_isEquivalence])
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ
    (DerivedCategory.Qh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory.{w} A)

omit [HasDerivedCategory.{w} A] in
/-- Precomposition with a quasi-isomorphism is bijective on homotopy classes into a
K-injective target. This supplies comparison arrows in proofs without selecting new objects. -/
theorem quasiIso_precomp_bijective_to_kInjective
    {X Y : DifferentialGradedCategory.K R (CochainComplex A ℤ)}
    (s : X ⟶ Y) (hs : quasiIso (R := R) (A := A) s)
    (I : DifferentialGradedCategory.K R (CochainComplex A ℤ)) [I.obj.IsKInjective] :
    Function.Bijective (fun t : Y ⟶ I => s ≫ t) := by
  letI := HasDerivedCategory.standard A
  let L := derivedQ (R := R) (A := A)
  haveI := Localization.inverts L (quasiIso (R := R) (A := A)) s hs
  constructor
  · intro a b hab
    apply (derivedQ_map_bijective_to_kInjective Y I).injective
    change L.map a = L.map b
    apply (cancel_epi (L.map s)).mp
    simpa only [← L.map_comp] using congrArg L.map hab
  · intro f
    obtain ⟨t, ht⟩ := (derivedQ_map_bijective_to_kInjective Y I).surjective
      (inv (L.map s) ≫ L.map f)
    refine ⟨t, (derivedQ_map_bijective_to_kInjective X I).injective ?_⟩
    change L.map (s ≫ t) = L.map f
    rw [L.map_comp, ht, IsIso.hom_inv_id_assoc]


end CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{w} A]

/-- Integral specialization of the explicit-base-ring enriched-to-derived functor. -/
@[stacks 09KX "integral enriched derived localization"]
abbrev derivedQ :
    DifferentialGradedCategory.K ℤ (CochainComplex A ℤ) ⥤ DerivedCategory.{w} A :=
  Over.derivedQ (R := ℤ) (A := A)

/-- Integral specialization of the enriched localization object comparison. -/
@[stacks 09KX "integral enriched localization object comparison"]
noncomputable abbrev derivedQObjIso (K : CochainComplex A ℤ) :
    derivedQ.obj (⟨K⟩ : DifferentialGradedCategory.K ℤ (CochainComplex A ℤ)) ≅
      DerivedCategory.Q.obj K :=
  Over.derivedQObjIso (R := ℤ) (A := A) K

/-- Compatibility name for the integral enriched derived localization instance. -/
@[stacks 09KX "integral enriched derived localization instance"]
abbrev derivedQIsLocalization :
    (derivedQ (A := A)).IsLocalization (quasiIso (A := A)) := inferInstance

end CategoryTheory.CochainComplex.Enriched
