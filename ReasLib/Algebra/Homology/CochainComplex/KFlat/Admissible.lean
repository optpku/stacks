module

public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.Triangulated
public import ReasLib.Algebra.Homology.HomologicalComplex.Admissible
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.TermwiseFlat
public import ReasLib.CategoryTheory.Monoidal.Flat.Colimit
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Admissible extensions of K-flat termwise-flat complexes

An admissible short exact sequence is split after forgetting the differential.  The split graded
sequence controls termwise flatness, while its associated distinguished triangle controls
K-flatness.  This file combines those two reusable closure mechanisms.
@stack 06Y2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex.IsKFlat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The K-flat part of admissible extension closure, independent of termwise flatness.
The degreewise splitting is used only inside this property proof. -/
theorem obj₃_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₁ : S.X₁.IsKFlat)
    (h₂ : S.X₂.IsKFlat)
    : S.X₃.IsKFlat := by
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  let T := CochainComplex.trianglehOfDegreewiseSplit S σ
  have hT : T ∈ distTriang (HomotopyCategory C (up ℤ)) :=
    (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).mpr
      ⟨S, σ, ⟨Iso.refl _⟩⟩
  exact HomotopyCategory.IsKFlat.obj₃_of_distinguished T hT h₁ h₂

/-- The K-flat part of admissible extension closure, independent of termwise flatness.
The degreewise splitting is used only inside this property proof. -/
theorem obj₂_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₁ : S.X₁.IsKFlat)
    (h₃ : S.X₃.IsKFlat)
    : S.X₂.IsKFlat := by
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  let T := CochainComplex.trianglehOfDegreewiseSplit S σ
  have hT : T ∈ distTriang (HomotopyCategory C (up ℤ)) :=
    (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).mpr
      ⟨S, σ, ⟨Iso.refl _⟩⟩
  exact HomotopyCategory.IsKFlat.obj₂_of_distinguished T hT h₁ h₃

/-- The K-flat part of admissible extension closure, independent of termwise flatness.
The degreewise splitting is used only inside this property proof. -/
theorem obj₁_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₂ : S.X₂.IsKFlat)
    (h₃ : S.X₃.IsKFlat)
    : S.X₁.IsKFlat := by
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  let T := CochainComplex.trianglehOfDegreewiseSplit S σ
  have hT : T ∈ distTriang (HomotopyCategory C (up ℤ)) :=
    (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).mpr
      ⟨S, σ, ⟨Iso.refl _⟩⟩
  exact HomotopyCategory.IsKFlat.obj₁_of_distinguished T hT h₂ h₃

end HomologicalComplex.IsKFlat

namespace HomologicalComplex.KFlat.termwiseFlat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- A retract of an exact additive functor is exact. -/
private theorem exactFunctor_of_retract {F G : C ⥤ C} [F.Additive] [G.Additive]
    (r : Retract G F) (hF : exactFunctor C C F) : exactFunctor C C G := by
  letI : PreservesFiniteLimits F := hF.1
  letI : PreservesFiniteColimits F := hF.2
  apply (Functor.exact_tfae G).out 1 3 |>.mp
  intro S hS
  rw [ShortComplex.exact_iff_isZero_homology]
  have hz := (ShortComplex.exact_iff_isZero_homology (S.map F)).mp (hS.map F)
  have h : S.mapNatTrans r.i ≫ S.mapNatTrans r.r = 𝟙 (S.map G) := by
    ext <;> change (r.i ≫ r.r).app _ = _ <;> rw [r.retract] <;> rfl
  rw [IsZero.iff_id_eq_zero]
  rw [← ShortComplex.homologyMap_id (S.map G), ← h, ShortComplex.homologyMap_comp]
  rw [hz.eq_of_tgt (ShortComplex.homologyMap (S.mapNatTrans r.i)) 0,
    zero_comp]

/-- Flatness descends to a specified retract; no object is selected from an existence proof. -/
private theorem flat_of_retract {X Y : C} (r : Retract X Y)
    (hY : CategoryTheory.MonoidalCategory.IsFlat Y) :
    CategoryTheory.MonoidalCategory.IsFlat X := by
  exact ⟨exactFunctor_of_retract (r.map (CategoryTheory.MonoidalCategory.tensoringRight C))
    hY.exact_tensor⟩

open CategoryTheory.MonoidalCategory in
/-- A binary coproduct of flat objects is flat, using exact finite sums. -/
private theorem flat_coprod (X Y : C) (hX : IsFlat X) (hY : IsFlat Y) :
    IsFlat (X ⨿ Y) := by
  letI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  let F := pair X Y
  have hF : ∀ j, IsFlat (F.obj j) := by
    rintro ⟨j⟩
    cases j
    · exact hX
    · exact hY
  exact IsFlat.colimit_of_exact F hF

/-- In an admissible short exact sequence of cochain complexes, K-flat termwise-flatness of the
first two terms implies it for the third. -/
@[stacks 06Y2 "degreewise-split companion, third term"]
theorem obj₃_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₁ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₁)
    (h₂ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₂) :
    HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₃ := by
  refine ⟨HomologicalComplex.IsKFlat.obj₃_of_admissible S hS h₁.1 h₂.1, ?_⟩
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  intro n
  exact flat_of_retract { i := (σ n).s, r := S.g.f n, retract := (σ n).s_g } (h₂.2 n)

/-- In an admissible short exact sequence of cochain complexes, K-flat termwise-flatness of the
outer terms implies it for the middle term. -/
@[stacks 06Y2 "degreewise-split companion, middle term"]
theorem obj₂_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₁ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₁)
    (h₃ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₃) :
    HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₂ := by
  refine ⟨HomologicalComplex.IsKFlat.obj₂_of_admissible S hS h₁.1 h₃.1, ?_⟩
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  intro n
  exact CategoryTheory.MonoidalCategory.IsFlat.ofIso
    (flat_coprod (S.X₁.X n) (S.X₃.X n) (h₁.2 n) (h₃.2 n))
    ((σ n).isoBinaryBiproduct ≪≫ biprod.isoCoprod _ _).symm

/-- In an admissible short exact sequence of cochain complexes, K-flat termwise-flatness of the
last two terms implies it for the first. -/
@[stacks 06Y2 "degreewise-split companion, first term"]
theorem obj₁_of_admissible (S : ShortComplex (CochainComplex C ℤ))
    (hS : IsAdmissibleShortExact (HomologicalComplex.forget C (up ℤ)) S)
    (h₂ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₂)
    (h₃ : HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₃) :
    HomologicalComplex.KFlat.termwiseFlat (up ℤ) S.X₁ := by
  refine ⟨HomologicalComplex.IsKFlat.obj₁_of_admissible S hS h₂.1 h₃.1, ?_⟩
  obtain ⟨σ⟩ :=
    (HomologicalComplex.isAdmissibleShortExact_forget_iff_nonempty_degreewiseSplitting S).mp hS
  intro n
  exact flat_of_retract { i := S.f.f n, r := (σ n).r, retract := (σ n).f_r } (h₂.2 n)

end HomologicalComplex.KFlat.termwiseFlat
