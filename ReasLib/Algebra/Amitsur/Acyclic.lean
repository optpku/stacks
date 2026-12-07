module

public import ReasLib.Algebra.Amitsur.Complex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial MonoidalCategory TensorProduct

noncomputable section

namespace Algebra.Amitsur.extended

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical contraction of the Čech conerve of a specified split monomorphism. -/
def conerveContraction {C : Type*} [Category* C] (f : Arrow C)
    [∀ n : ℕ, HasWidePushout f.left (fun _ : Fin (n + 1) ↦ f.right) (fun _ ↦ f.hom)]
    (r : f.right ⟶ f.left) (hr : f.hom ≫ r = 𝟙 _) :
    CosimplicialObject.Augmented.ExtraCodegeneracy f.augmentedCechConerve where
  s' := WidePushout.desc (𝟙 _) (fun _ ↦ r) (fun _ ↦ hr)
  s n := WidePushout.desc (WidePushout.head _)
    (Fin.cases (r ≫ WidePushout.head _) (WidePushout.ι _)) (by
      intro i
      cases i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ, ← Category.assoc, hr, Category.id_comp]
      exact WidePushout.arrow_ι (fun _ : Fin (n + 1) ↦ f.hom) _)
  η_comp_s' := by simp [Arrow.augmentedCechConerve]
  δ₁_comp_s₀ := by
    dsimp [CosimplicialObject.δ, SimplexCategory.δ, Arrow.augmentedCechConerve, Arrow.cechConerve]
    apply WidePushout.hom_ext
    · intro j
      fin_cases j
      simp
    · simp
  δ₀_comp_s n := by
    dsimp [CosimplicialObject.δ, SimplexCategory.δ, Arrow.augmentedCechConerve, Arrow.cechConerve]
    apply WidePushout.hom_ext <;> simp
  δ_comp_s n i := by
    dsimp [CosimplicialObject.δ, SimplexCategory.δ, Arrow.augmentedCechConerve, Arrow.cechConerve]
    apply WidePushout.hom_ext
    · intro j
      induction j using Fin.cases <;> simp
    · simp
  σ_comp_s n i := by
    dsimp [CosimplicialObject.σ, SimplexCategory.σ, Arrow.augmentedCechConerve, Arrow.cechConerve]
    apply WidePushout.hom_ext
    · intro j
      induction j using Fin.cases <;> simp
    · simp

section ContractionFormulas

variable {C : Type*} [Category* C] (f : Arrow C)
    [∀ n : ℕ, HasWidePushout f.left (fun _ : Fin (n + 1) ↦ f.right) (fun _ ↦ f.hom)]
    (r : f.right ⟶ f.left) (hr : f.hom ≫ r = 𝟙 _)

/-- The extra codegeneracy evaluates the first factor using the specified retraction. -/
@[reassoc]
theorem conerveContraction_ι_zero (n : ℕ) :
    WidePushout.ι (fun _ : Fin (n + 2) ↦ f.hom) 0 ≫
        (conerveContraction f r hr).s n =
      r ≫ WidePushout.head (fun _ : Fin (n + 1) ↦ f.hom) := by
  simp [conerveContraction]

/-- Every remaining factor keeps its canonical inclusion, with its index shifted down. -/
@[reassoc]
theorem conerveContraction_ι_succ (n : ℕ) (i : Fin (n + 1)) :
    WidePushout.ι (fun _ : Fin (n + 2) ↦ f.hom) i.succ ≫
        (conerveContraction f r hr).s n =
      WidePushout.ι (fun _ : Fin (n + 1) ↦ f.hom) i := by
  simp [conerveContraction]

/-- The retraction in the augmentation degree is the given retraction on the unique factor. -/
@[reassoc]
theorem conerveContraction_ι_point :
    WidePushout.ι (fun _ : Fin 1 ↦ f.hom) 0 ≫
        (conerveContraction f r hr).s' = r := by
  simp [conerveContraction]

end ContractionFormulas

/-- The given algebra retraction contracts the algebraic Čech conerve.  The first factor is
sent through that retraction; all remaining factors retain their canonical inclusions. -/
def algebraContraction (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (s : A →ₐ[R] R) :
    CosimplicialObject.Augmented.ExtraCodegeneracy (ringArrow R A).augmentedCechConerve :=
  conerveContraction (ringArrow R A) (CommAlgCat.ofHom s) (by
    ext)


/-- Tensoring the algebraic contraction with the coefficient module gives the contraction
of the actual Amitsur augmented cosimplicial module, including its specified point `M`. -/
def coefficientContraction (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (s : A →ₐ[R] R) :
    CosimplicialObject.Augmented.ExtraCodegeneracy (augmented R A M) := by
  let ed := (algebraContraction R A s).map (coefficientFunctor R M)
  exact {
    s' := ed.s' ≫ (λ_ (ModuleCat.of R M)).hom
    s := ed.s
    η_comp_s' := by
      change ((λ_ (ModuleCat.of R M)).inv ≫
        (tensorAugmented R A M).hom.app ⦋0⦌) ≫ (ed.s' ≫ _) = _
      rw [Category.assoc, ← Category.assoc ((tensorAugmented R A M).hom.app ⦋0⦌),
        ed.η_comp_s']
      change (λ_ (ModuleCat.of R M)).inv ≫ 𝟙 _ ≫ (λ_ (ModuleCat.of R M)).hom = 𝟙 _
      simp
    δ₁_comp_s₀ := by
      change (tensorAugmented R A M).right.δ 1 ≫ ed.s 0 =
        (ed.s' ≫ _) ≫ ((λ_ (ModuleCat.of R M)).inv ≫ _)
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using ed.δ₁_comp_s₀
    δ₀_comp_s := ed.δ₀_comp_s
    δ_comp_s := ed.δ_comp_s
    σ_comp_s := ed.σ_comp_s }

/-- The contraction identity at the first non-augmented term. -/
theorem contraction_zero {R : Type u} [CommRing R]
    {X : CosimplicialObject.Augmented (ModuleCat R)}
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy X) :
    (AlternatingCofaceMapComplex.objD X.right 0 ≫ ed.s 0) +
      (ed.s' ≫ X.hom.app ⦋0⦌ : X.right.obj ⦋0⦌ ⟶ X.right.obj ⦋0⦌) = 𝟙 _ := by
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two,
    Preadditive.add_comp, ed.δ₀_comp_s, ed.δ₁_comp_s₀]

/-- The alternating sum of positive cofaces cancels against the preceding contraction. -/
theorem contraction_succ {R : Type u} [CommRing R]
    {X : CosimplicialObject.Augmented (ModuleCat R)}
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy X) (n : ℕ) :
    (AlternatingCofaceMapComplex.objD X.right (n + 1) ≫ ed.s (n + 1)) +
      (ed.s n ≫ AlternatingCofaceMapComplex.objD X.right n) = 𝟙 _ := by
  rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_zsmul, Finset.sum_neg_distrib, Preadditive.add_comp,
    Preadditive.neg_comp, Preadditive.sum_comp, Preadditive.zsmul_comp,
    ed.δ₀_comp_s, ed.δ_comp_s, AlternatingCofaceMapComplex.objD,
    Preadditive.comp_sum, Preadditive.comp_zsmul]
  abel

/-- Positive differentials of the actual extended complex are the alternating coface sums. -/
theorem contraction_extended_d {R : Type u} [CommRing R]
    (X : CosimplicialObject.Augmented (ModuleCat R)) (n : ℕ) :
    (AlternatingCofaceMapComplex.extended X).d (n + 1) (n + 2) =
      AlternatingCofaceMapComplex.objD X.right n := by
  change ((alternatingCofaceMapComplex _).obj X.right).d n (n + 1) = _
  simp [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj]

/-- An extra codegeneracy gives explicit preimages of every cocycle, including degree zero. -/
theorem acyclic_of_contraction {R : Type u} [CommRing R]
    {X : CosimplicialObject.Augmented (ModuleCat R)}
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy X) :
    (AlternatingCofaceMapComplex.extended X).Acyclic := by
  intro n
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' (AlternatingCofaceMapComplex.extended X) (i := 0) (j := 0) (k := 1) CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (AlternatingCofaceMapComplex.extended X).d 0 1 x = 0 at hx
    rw [AlternatingCofaceMapComplex.extended_d_zero_one] at hx
    refine ⟨0, ?_⟩
    have h := congrArg (fun f ↦ f x) ed.η_comp_s'
    change ed.s' (X.hom.app ⦋0⦌ x) = x at h
    erw [hx, map_zero] at h
    simpa using h
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' (AlternatingCofaceMapComplex.extended X) (i := n) (j := n + 1) (k := n + 2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)), ShortComplex.moduleCat_exact_iff]
    intro x hx
    cases n with
    | zero =>
      change (AlternatingCofaceMapComplex.extended X).d 1 2 x = 0 at hx
      rw [contraction_extended_d X 0] at hx
      refine ⟨ed.s' x, ?_⟩
      change (AlternatingCofaceMapComplex.extended X).d 0 1 (ed.s' x) = x
      rw [AlternatingCofaceMapComplex.extended_d_zero_one]
      have h := congrArg (fun f ↦ f x) (contraction_zero ed)
      change @HAdd.hAdd (X.right.obj ⦋0⦌) (X.right.obj ⦋0⦌) (X.right.obj ⦋0⦌) _
        (ed.s 0 (AlternatingCofaceMapComplex.objD X.right 0 x))
        (X.hom.app ⦋0⦌ (ed.s' x)) = x at h
      erw [hx, map_zero, zero_add] at h
      exact h
    | succ n =>
      change (AlternatingCofaceMapComplex.extended X).d (n + 2) (n + 3) x = 0 at hx
      rw [contraction_extended_d X (n + 1)] at hx
      refine ⟨ed.s n x, ?_⟩
      change (AlternatingCofaceMapComplex.extended X).d (n + 1) (n + 2) (ed.s n x) = x
      rw [contraction_extended_d]
      have h := congrArg (fun f ↦ f x) (contraction_succ ed n)
      change ed.s (n + 1) (AlternatingCofaceMapComplex.objD X.right (n + 1) x) +
        AlternatingCofaceMapComplex.objD X.right n (ed.s n x) = x at h
      erw [hx, map_zero, zero_add] at h
      exact h

/-- If the structure map of a commutative algebra admits an algebra retraction, then its
extended Amitsur cochain complex with coefficients in any module is acyclic. -/
theorem acyclicOfSection (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (s : A →ₐ[R] R) :
    (Algebra.Amitsur.extended R A M).Acyclic := by
  exact acyclic_of_contraction (coefficientContraction R A M s)

/-- If a commutative algebra is faithfully flat over its base ring, then its extended
Amitsur cochain complex with coefficients in any module is acyclic. -/
theorem acyclicOfFaithfullyFlat (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R A] [AddCommGroup M] [Module R M] :
    (Algebra.Amitsur.extended R A M).Acyclic := by
  let K := Algebra.Amitsur.extended R A M
  let L := Algebra.Amitsur.extended A (A ⊗[R] A) (A ⊗[R] M)
  let e := BaseChange.extendedEquiv R A A M
  -- Multiplication gives the A-algebra retraction a ⊗ b ↦ a * b.
  have hL : L.Acyclic := acyclicOfSection A (A ⊗[R] A) (A ⊗[R] M)
    (Algebra.TensorProduct.lift (AlgHom.id A A) (AlgHom.id R A) (fun _ _ ↦ .all _ _))
  intro n
  cases n with
  | zero =>
    have hbase : Function.Exact (L.d 0 0).hom (L.d 0 1).hom := by
      apply LinearMap.exact_iff.mpr
      exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
        ((HomologicalComplex.exactAt_iff' L (i := 0) (j := 0) (k := 1)
          CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)).mp (hL 0))).symm
    have hzK : K.d 0 0 = 0 := K.shape 0 0 (by decide)
    have hzL : L.d 0 0 = 0 := L.shape 0 0 (by decide)
    have comm : (L.d 0 0).hom ∘ₗ (e 0).toLinearMap =
        (e 0).toLinearMap ∘ₗ
          TensorProduct.AlgebraTensorModule.lTensor A A (K.d 0 0).hom := by
      simp [hzK, hzL]
    have ht := (Function.Exact.iff_of_ladder_linearEquiv
      (e₁ := e 0) (e₂ := e 0) (e₃ := e 1) comm
      (BaseChange.extendedEquiv_d R A A M 0).symm).mp hbase
    have h := Module.FaithfullyFlat.lTensor_reflects_exact R A
      (K.d 0 0).hom (K.d 0 1).hom ht
    rw [HomologicalComplex.exactAt_iff' K (i := 0) (j := 0) (k := 1)
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (LinearMap.exact_iff.mp h).symm
  | succ n =>
    have hbase : Function.Exact (L.d n (n + 1)).hom (L.d (n + 1) (n + 2)).hom := by
      apply LinearMap.exact_iff.mpr
      exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
        ((HomologicalComplex.exactAt_iff' L (i := n) (j := n + 1) (k := n + 2)
          (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1))).mp
            (hL (n + 1)))).symm
    have ht := (Function.Exact.iff_of_ladder_linearEquiv
      (e₁ := e n) (e₂ := e (n + 1)) (e₃ := e (n + 2))
      (BaseChange.extendedEquiv_d R A A M n).symm
      (BaseChange.extendedEquiv_d R A A M (n + 1)).symm).mp hbase
    have h := Module.FaithfullyFlat.lTensor_reflects_exact R A
      (K.d n (n + 1)).hom (K.d (n + 1) (n + 2)).hom ht
    rw [HomologicalComplex.exactAt_iff' K (i := n) (j := n + 1) (k := n + 2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (LinearMap.exact_iff.mp h).symm

end Algebra.Amitsur.extended
