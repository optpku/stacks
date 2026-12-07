module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit.Finite
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit.Truncation

/-!
# Total-right-derived colimit comparison with a common lower bound

The comparison used here is always `colimitComparison`, defined by the
images of the colimit injections. This file provides transport along a map of
complex diagrams and combines finite-window comparison with fixed-degree
truncation stability. The ordinary right-derived comparisons on the heart are
independent hypotheses; it does not assert that preservation of filtered colimits
by the underived functor implies preservation by its higher derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe w wA wB uA vA uB vB

namespace CategoryTheory.Functor.RightDerived.Cochain

/-- Categorical cancellation for a specified comparison square. -/
theorem isIso_of_comparison_square
    {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₀ : C}
    (l : X₀ ⟶ X₁) (c : X₁ ⟶ X₂) (m : X₂ ⟶ X₃)
    (f : X₀ ⟶ Y₀) (i : Y₀ ⟶ X₃)
    [IsIso l] [IsIso c] [IsIso m] [IsIso i]
    (hsq : l ≫ c ≫ m = f ≫ i) :
    IsIso f := by
  letI : IsIso (l ≫ c ≫ m) := inferInstance
  letI : IsIso (f ≫ i) := by
    rw [← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right f i

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]
variable {J : Type*} [Category J]
  {K L : J ⥤ CochainComplex A ℤ} [HasColimit K] [HasColimit L]
  (τ : K ⟶ L) (p : ℤ)
  [HasColimit (K ⋙ homology F p)] [HasColimit (L ⋙ homology F p)]

/-- Transport invertibility of the specified comparison along a diagram map
which induces isomorphisms both stagewise and on the derived homology of the
colimit. This is a reduction step, with no finite-window comparison assumed
implicitly and no choice of a replacement comparison. -/
theorem colimitComparison_isIso_of_diagramMap
    (hτ : ∀ j, IsIso ((homology F p).map (τ.app j)))
    (hcolim : IsIso ((homology F p).map (colimMap τ)))
    (hL : IsIso (colimitComparison F L p)) :
    IsIso (colimitComparison F K p) := by
  have hsq :
      colimMap (whiskerRight τ (homology F p)) ≫ colimitComparison F L p =
        colimitComparison F K p ≫ (homology F p).map (colimMap τ) := by
    apply colimit.hom_ext
    intro j
    simp only [ι_colimMap_assoc, whiskerRight_app, ι_colimitComparison,
      ι_colimitComparison_assoc, colimitStageMap]
    exact ((homology F p).map_comp (τ.app j) (colimit.ι L j)).symm.trans
      ((congrArg (fun f => (homology F p).map f) (ι_colimMap τ j).symm).trans
        ((homology F p).map_comp (colimit.ι K j) (colimMap τ)))
  let σ := whiskerRight τ (homology F p)
  letI (j : J) : IsIso (σ.app j) := hτ j
  letI : IsIso σ := NatIso.isIso_of_isIso_app σ
  letI : IsIso (colimitComparison F L p) := hL
  letI : IsIso ((homology F p).map (colimMap τ)) := hcolim
  letI : IsIso (colimitComparison F K p ≫ (homology F p).map (colimMap τ)) := by
    rw [← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right (colimitComparison F K p)
    ((homology F p).map (colimMap τ))

section CommonLowerBound

variable [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
  [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
  [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
  [(functor F).CommShift ℤ] [(functor F).IsTriangulated]

/-- The canonical total-derived comparison for a diagram with a common termwise
lower bound. All ordinary right-derived comparisons on the heart are required:
preservation by the underived functor alone does not imply this conclusion.
The argument works for any shape with exact colimits, in particular filtered
colimits; no finite cohomological dimension is required. -/
theorem colimitComparison_isIso_of_common_lower_bound
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a)
    (hF : PreservesDerivedLowerBounds F)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F K p) := by
  let r := max a (p + 1)
  have har : a ≤ r := le_max_left _ _
  have hpr : p + 1 ≤ r := le_max_right _ _
  let L := K ⋙ brutalUpperFunctor r
  have hwindow : FilteredColimit.Finite.InFiniteWindow L a r := by
    have hbounds := brutalUpper_finiteWindow K a r hK
    exact ⟨har, fun j => (hbounds j).1, fun j => (hbounds j).2⟩
  letI : IsIso (colimitComparison F L p) :=
    FilteredColimit.Finite.finiteWindow_colimitComparison_isIso_of_triangulated
      F L a r p hwindow hRD
  exact isIso_of_comparison_square
    (fixedDegreeColimitIso F K r p hF hpr).hom
    (colimitComparison F L p)
    ((homology F p).map (brutalUpperColimitIso K r).hom)
    (colimitComparison F K p)
    (fixedDegreeIso F hF (colimit K) r p hpr).hom
    (fixedDegreeIso_colimitComparison F K r p hF hpr)

/-- The comparison isomorphism has the original canonical comparison as its hom.
Its inverse is taken only after proving invertibility of that specified map. -/
def commonLowerBoundColimitIso
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a)
    (hF : PreservesDerivedLowerBounds F)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q))) :
    colimit (K ⋙ homology F p) ≅ (homology F p).obj (colimit K) := by
  letI := colimitComparison_isIso_of_common_lower_bound F K a p hK hF hRD
  exact asIso (colimitComparison F K p)

@[simp]
theorem commonLowerBoundColimitIso_hom
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a)
    (hF : PreservesDerivedLowerBounds F)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q))) :
    (commonLowerBoundColimitIso F K a p hK hF hRD).hom =
      colimitComparison F K p := rfl

/-- Each colimit injection recovers the actual derived image of that injection. -/
@[reassoc]
theorem ι_commonLowerBoundColimitIso
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a)
    (hF : PreservesDerivedLowerBounds F)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q)))
    (j : J) :
    colimit.ι (K ⋙ homology F p) j ≫
        (commonLowerBoundColimitIso F K a p hK hF hRD).hom =
      (homology F p).map (colimit.ι K j) :=
  ι_colimitComparison F K p j

end CommonLowerBound

end CategoryTheory.Functor.RightDerived.Cochain
