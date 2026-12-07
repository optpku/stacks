module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteThreeTermModel
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace FiniteCurveComplexModel
variable (R : Type u) [Ring R] [Finite R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (K : CochainComplex (DiscreteModuleCat R G) ℤ)

/-- The canonical upper truncation supplies cycles, not raw degree-two cochains. -/
abbrev window := (K.truncLE 2).sc 1

/-- Realize the three actual terms of this canonical truncation. -/
abbrev windowCochain :=
  (FiniteThreeTermModel.cochain R G (window R G K)).extend ComplexShape.embeddingUpNat

/-- Normalize the actual predecessor index in the short-complex window. -/
def windowZeroIso : (FiniteThreeTermModel.cochain R G (window R G K)).X 0 ≅
    (K.truncLE 2).X 0 :=
  (K.truncLE 2).XIsoOfEq ((ComplexShape.up ℤ).prev_eq'
    (show (ComplexShape.up ℤ).Rel 0 1 from by decide))

/-- Normalize the actual successor index in the short-complex window. -/
def windowTwoIso : (FiniteThreeTermModel.cochain R G (window R G K)).X 2 ≅
    (K.truncLE 2).X 2 :=
  (K.truncLE 2).XIsoOfEq ((ComplexShape.up ℤ).next_eq'
    (show (ComplexShape.up ℤ).Rel 1 2 from by decide))

theorem windowCochain_isZero (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((windowCochain R G K).X i) := by
  by_cases hi0 : 0 ≤ i
  · lift i to ℕ using hi0 with n
    rcases n with _ | _ | _ | n
    · omega
    · omega
    · omega
    · exact (isZero_zero _).of_iso
        ((FiniteThreeTermModel.cochain R G (window R G K)).extendXIso
          ComplexShape.embeddingUpNat (i := n + 3) rfl)
  · apply (FiniteThreeTermModel.cochain R G (window R G K)).isZero_extend_X
      ComplexShape.embeddingUpNat i
    intro n hn
    change (n : ℤ) = i at hn
    omega

/-- The degree maps of the zero-extension comparison, using only the standard
extension identifications and the window's index normalizations. -/
def windowComponent (i : ℤ) : (windowCochain R G K).X i ⟶ (K.truncLE 2).X i :=
  if h0 : i = 0 then
    ((windowCochain R G K).XIsoOfEq h0).hom ≫
    ((FiniteThreeTermModel.cochain R G (window R G K)).extendXIso
      ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫ (windowZeroIso R G K).hom ≫
    ((K.truncLE 2).XIsoOfEq h0).inv
  else if h1 : i = 1 then
    ((windowCochain R G K).XIsoOfEq h1).hom ≫
    ((FiniteThreeTermModel.cochain R G (window R G K)).extendXIso
      ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom ≫
    ((K.truncLE 2).XIsoOfEq h1).inv
  else if h2 : i = 2 then
    ((windowCochain R G K).XIsoOfEq h2).hom ≫
    ((FiniteThreeTermModel.cochain R G (window R G K)).extendXIso
      ComplexShape.embeddingUpNat (i := 2) (i' := 2) rfl).hom ≫ (windowTwoIso R G K).hom ≫
    ((K.truncLE 2).XIsoOfEq h2).inv
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Explicit zero-extension comparison to the canonical truncation. In
degrees 0,1,2 it is the standard extension identification; elsewhere it is zero. -/
def windowMap : windowCochain R G K ⟶ K.truncLE 2 where
  f := windowComponent R G K
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    symm
    by_cases h0 : i = 0
    · subst i
      change (windowCochain R G K).d 0 1 ≫ windowComponent R G K 1 =
        windowComponent R G K 0 ≫ (K.truncLE 2).d 0 1
      rw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
        (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl]
      simp only [windowComponent, dite_true, dite_false, show (1 : ℤ) ≠ 0 from by decide,
        HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
        Category.id_comp, Category.comp_id]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simp [windowZeroIso, CochainComplex.of.d,
        FiniteThreeTermModel.cochain, FiniteThreeTermModel.differential, window]
      change (K.truncLE 2).d ((ComplexShape.up ℤ).prev 1) 1 ≫ 𝟙 _ =
        (K.truncLE 2).d ((ComplexShape.up ℤ).prev 1) 1
      exact Category.comp_id _
    by_cases h1 : i = 1
    · subst i
      change (windowCochain R G K).d 1 2 ≫ windowComponent R G K 2 =
        windowComponent R G K 1 ≫ (K.truncLE 2).d 1 2
      rw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
        (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl]
      simp only [windowComponent, dite_true, dite_false, show (1 : ℤ) ≠ 0 from by decide,
        show (2 : ℤ) ≠ 0 from by decide, show (2 : ℤ) ≠ 1 from by decide,
        HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
        Category.id_comp, Category.comp_id]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simp [windowTwoIso, CochainComplex.of.d,
        FiniteThreeTermModel.cochain, FiniteThreeTermModel.differential, window]
      change (K.truncLE 2).d 1 2 = 𝟙 _ ≫ (K.truncLE 2).d 1 2
      exact (Category.id_comp _).symm
    by_cases h2 : i = 2
    · subst i
      change (windowCochain R G K).d 2 3 ≫ windowComponent R G K 3 =
        windowComponent R G K 2 ≫ (K.truncLE 2).d 2 3
      have hz := (K.truncLE 2).isZero_of_isStrictlyLE 2 3
      simp [windowComponent, hz.eq_of_tgt ((K.truncLE 2).d 2 3) 0]
    exact (windowCochain_isZero R G K i (by omega)).eq_of_src _ _

theorem windowMap_isIso [K.IsStrictlyGE 0] : IsIso (windowMap R G K) := by
  haveI : ∀ i, IsIso ((windowMap R G K).f i) := by
    intro i
    by_cases h0 : i = 0
    · subst i
      dsimp [windowMap, windowComponent]
      infer_instance
    by_cases h1 : i = 1
    · subst i
      dsimp [windowMap, windowComponent]
      infer_instance
    by_cases h2 : i = 2
    · subst i
      dsimp [windowMap, windowComponent]
      infer_instance
    have hs := windowCochain_isZero R G K i (by omega)
    have ht : IsZero ((K.truncLE 2).X i) := by
      by_cases hi : i < 0
      · exact (K.truncLE 2).isZero_of_isStrictlyGE 0 i hi
      · exact (K.truncLE 2).isZero_of_isStrictlyLE 2 i (by omega)
    have h : (windowMap R G K).f i = (hs.iso ht).hom := hs.eq_of_src _ _
    rw [h]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The finite subcomplex of the actual canonical truncation. -/
abbrev finiteCochain :=
  (FiniteThreeTermModel.cochain R G (FiniteThreeTermModel.model R G (window R G K))).extend
    ComplexShape.embeddingUpNat

/-- The actual comparison is inclusion of representatives/boundary lifts,
then the truncation inclusion. No desired comparison map is assumed. -/
def inclusion : finiteCochain R G K ⟶ K :=
  HomologicalComplex.extendMap
      (FiniteThreeTermModel.cochainInclusion R G (window R G K)) ComplexShape.embeddingUpNat ≫
    windowMap R G K ≫ K.ιTruncLE 2

/-- This comparison is a quasi-isomorphism precisely under the actual lower
support and upper cohomology bound; it is not asserted for arbitrary complexes. -/
theorem inclusion_quasiIso [K.IsStrictlyGE 0]
    (hvan : ∀ i : ℤ, 2 < i → IsZero (K.homology i)) : QuasiIso (inclusion R G K) := by
  letI := FiniteThreeTermModel.cochainInclusion_quasiIso R G (window R G K)
  letI := windowMap_isIso R G K
  letI : QuasiIso (K.ιTruncLE 2) := by
    apply (K.quasiIso_ιTruncLE_iff 2).2
    exact (K.isLE_iff 2).2 (fun i hi ↦
      (K.exactAt_iff_isZero_homology i).2 (hvan i hi))
  dsimp only [inclusion]
  infer_instance

/-- Finite homology of the given complex makes every term of this specific
three-term model finite. Source curve finiteness will discharge these classes. -/
theorem finite_terms [K.IsStrictlyGE 0]
    [Finite (K.homology 0).obj.V] [Finite (K.homology 1).obj.V] [Finite (K.homology 2).obj.V]
    (i : ℤ) : Finite ((finiteCochain R G K).X i).obj.V := by
  let L := FiniteThreeTermModel.cochain R G (window R G K)
  letI := windowMap_isIso R G K
  have hfinite (n : ℕ) (hn : n ≤ 2) : Finite (L.homology n).obj.V := by
    letI : QuasiIsoAt (K.ιTruncLE 2) (n : ℤ) :=
      K.quasiIsoAt_ιTruncLE 2 n (by omega)
    let e := (L.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl).symm ≪≫
      isoOfQuasiIsoAt (windowMap R G K ≫ K.ιTruncLE 2) (n : ℤ)
    haveI : Finite (K.homology (n : ℤ)).obj.V := by
      interval_cases n <;> infer_instance
    exact Finite.of_equiv (K.homology (n : ℤ)).obj.V
      ((FiniteThreeTermModel.coefficients R G).mapIso e).toLinearEquiv.toEquiv.symm
  letI : Finite (L.homology 0).obj.V := hfinite 0 (by decide)
  letI : Finite (L.homology 1).obj.V := hfinite 1 (by decide)
  letI : Finite (L.homology 2).obj.V := hfinite 2 (by decide)
  letI : Finite (FiniteThreeTermModel.H0 R G (window R G K)) :=
    FiniteThreeTermModel.finite_H0 R G (window R G K)
  letI : Finite (FiniteThreeTermModel.H1 R G (window R G K)) :=
    FiniteThreeTermModel.finite_H1 R G (window R G K)
  letI : Finite (FiniteThreeTermModel.H2 R G (window R G K)) :=
    FiniteThreeTermModel.finite_H2 R G (window R G K)
  let M := FiniteThreeTermModel.cochain R G (FiniteThreeTermModel.model R G (window R G K))
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    letI : Finite (M.X n).obj.V := FiniteThreeTermModel.finite_model_terms R G (window R G K) n
    exact Finite.of_equiv (M.X n).obj.V
      ((FiniteThreeTermModel.coefficients R G).mapIso
        (M.extendXIso ComplexShape.embeddingUpNat (i := n) rfl)).toLinearEquiv.toEquiv.symm
  · have hz := M.isZero_extend_X ComplexShape.embeddingUpNat i (by simpa using hi)
    letI : Subsingleton ((finiteCochain R G K).X i).obj.V :=
      ModuleCat.subsingleton_of_isZero ((FiniteThreeTermModel.coefficients R G).map_isZero hz)
    infer_instance

end FiniteCurveComplexModel
