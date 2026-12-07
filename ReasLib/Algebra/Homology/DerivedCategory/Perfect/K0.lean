module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Derived.Postnikov
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.K0
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.K0.GrothendieckGroup
import Mathlib.Tactic.CrossRefAttribute

/-!
# K₀ of perfect derived modules

This leaf owns the source-facing Euler-characteristic map and the additive K₀ comparison
interface for perfect derived `R`-modules. Degree-zero complexes define the projective-to-perfect
homomorphism. Stupid truncations prove surjectivity; an Euler invariant proves injectivity inside
Prop. The forward comparison is the unique inverse of that specified homomorphism.

@stack 0AFY
@stack 0FCU
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated
open CategoryTheory.Limits
open CategoryTheory.CochainComplex
open CategoryTheory.CochainComplex.Brutal
open ComplexShape HomologicalComplex
open scoped ZeroObject BigOperators

noncomputable section

universe u

namespace CategoryTheory

variable (R : Type u) [Ring R]

/-- The source-facing predicate that a class is represented by a bounded finite-projective
complex. -/
@[stacks 0AFY "Euler characteristic represented by a finite-projective complex"]
def IsEulerCharacteristicValue (K : PerfectDerived R)
    (c : ModuleCat.K0.projective R) : Prop :=
  ∃ (L : CochainComplex (ModuleCat R) ℤ) (_ : K.obj ≅ DerivedCategory.Q.obj L)
    (_ : CochainComplex.IsBoundedFiniteProjective L),
    c = L.eulerCharacteristic

/-- A map on perfect objects satisfying the three source clauses for an Euler characteristic. -/
@[stacks 0AFY "Euler characteristic map on perfect derived objects"]
structure EulerCharacteristicMap (R : Type u) [Ring R] where
  /-- The class assigned to a perfect derived object. -/
  value : PerfectDerived R → ModuleCat.K0.projective R
  /-- The class changes by `n.negOnePow` under a cohomological shift. -/
  shift : ∀ (K : PerfectDerived R) (n : ℤ),
    value (K⟦n⟧) = n.negOnePow • value K
  /-- The class is additive on distinguished triangles of perfect objects. -/
  triangle : ∀ {T : Triangle (PerfectDerived R)}, T ∈ distTriang (PerfectDerived R) →
    value T.obj₂ = value T.obj₁ + value T.obj₃
  /-- The value agrees with the alternating sum of every bounded finite-projective representative.
  -/
  representative : ∀ (K : PerfectDerived R) (c : ModuleCat.K0.projective R),
    IsEulerCharacteristicValue R K c → value K = c

/-- Lemma 15.120.1 (0AFY): an Euler-characteristic map with shift, triangle, and representative
properties exists for perfect derived `R`-modules. -/
@[stacks 0AFY "Lemma 15.120.1, Euler characteristic map"]
theorem exists_eulerCharacteristicMap : Nonempty (EulerCharacteristicMap R) := sorry
-- Proof strategy: assign to each perfect object the Euler class of a bounded finite-projective
-- representative; prove independence with `CochainComplex.eulerCharacteristic_eq_of_quasiIso`,
-- then obtain the shift and triangle laws from the shifted representative and mapping-cone
-- formulas and discharge `representative` by the same independence theorem.

/-- The complex with a given finite-projective module in degree zero is bounded finite projective. -/
theorem finiteProjective_single (M : ModuleCat.FiniteProjective R) :
    CochainComplex.IsBoundedFiniteProjective
      ((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj) := by
  let L := (HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj
  have hterms (i : ℤ) : ModuleCat.finiteProjective R (L.X i) := by
    by_cases hi : i = 0
    · subst i
      simpa only [L, HomologicalComplex.single_obj_X_self] using M.property
    · letI : Subsingleton (L.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M.obj i hi)
      exact ModuleCat.finiteProjective_of_subsingleton R _
  exact ⟨⟨0, 0, inferInstance, inferInstance⟩,
    fun i ↦ (hterms i).1, fun i ↦ (hterms i).2⟩

/-- A finite-projective module placed in degree zero, with its explicit perfect representative. -/
noncomputable def perfectSingle (M : ModuleCat.FiniteProjective R) : PerfectDerived R :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj,
    (HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj,
    Iso.refl _, finiteProjective_single R M⟩

/-- The alternating class of a degree-zero complex is the original module class. -/
theorem finiteProjective_single_eulerCharacteristic (M : ModuleCat.FiniteProjective R) :
    @CochainComplex.eulerCharacteristic R _
      ((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj)
      (finiteProjective_single R M) = ModuleCat.K0.projectiveOf R M := by
  letI := finiteProjective_single R M
  rw [CochainComplex.eulerCharacteristic_eq_sum_Icc _
    (a := 0) (b := 0) inferInstance inferInstance]
  simp only [Finset.Icc_self, Finset.sum_singleton, Int.negOnePow_zero, one_smul]
  congr 1

/-- The zeroth Grothendieck group of the perfect derived category of `R`. -/
@[stacks 0FCU "Grothendieck group of perfect derived modules"]
abbrev PerfectK0 (R : Type u) [Ring R] : Type (u + 1) :=
  TriangulatedK0 (PerfectDerived R)

/-- An additive comparison between the perfect-derived and projective module K₀ groups. -/
@[stacks 0FCU "comparison of perfect-derived and projective K₀"]
structure K0Comparison (R : Type u) [Ring R] where
  /-- The homomorphism induced by the Euler characteristic. -/
  map : PerfectK0 R →+ ModuleCat.K0.projective R
  /-- The inverse homomorphism given by degree-zero perfect modules. -/
  inverse : ModuleCat.K0.projective R →+ PerfectK0 R
  /-- The inverse is a left inverse of the comparison map. -/
  left_inverse : Function.LeftInverse inverse map
  /-- The inverse is a right inverse of the comparison map. -/
  right_inverse : Function.RightInverse inverse map

/-- The comparison homomorphism in a `K0Comparison` is bijective. -/
@[stacks 0FCU "bijectivity of the K₀ comparison"]
theorem K0Comparison.bijective (h : K0Comparison R) : Function.Bijective h.map :=
  ⟨h.left_inverse.injective, h.right_inverse.surjective⟩
-- Proof strategy: derive injectivity from `h.left_inverse.injective` and surjectivity from
-- `h.right_inverse.surjective`.

/-- The additive equivalence carried by a `K0Comparison`. -/
@[stacks 0FCU "perfect-derived and projective K₀ equivalence"]
noncomputable def K0Comparison.equiv (h : K0Comparison R) :
    PerfectK0 R ≃+ ModuleCat.K0.projective R :=
  { toFun := h.map
    invFun := h.inverse
    left_inv := h.left_inverse
    right_inv := h.right_inverse
    map_add' := h.map.map_add }

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero projective objects respect the short-exact Grothendieck relations. -/
theorem perfectSingle_relations :
    ObjectProperty.GrothendieckGroup.relations (ModuleCat.finiteProjective R) ≤
      (FreeAbelianGroup.lift fun M ↦ TriangulatedK0.of (perfectSingle R M)).ker := by
  rw [ObjectProperty.GrothendieckGroup.relations, AddSubgroup.closure_le]
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  let S' := (S.map (ModuleCat.finiteProjective R).ι).map
    (HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0)
  have hS' : S'.ShortExact := hS.map_of_exact _
  let P : ObjectProperty (DerivedCategory (ModuleCat R)) := DerivedCategory.IsPerfect
  let t := DerivedCategory.triangleOfSES hS'
  let T : Triangle (PerfectDerived R) := Triangle.mk
    (ObjectProperty.homMk t.mor₁ : perfectSingle R S.X₁ ⟶ perfectSingle R S.X₂)
    (ObjectProperty.homMk t.mor₂ : perfectSingle R S.X₂ ⟶ perfectSingle R S.X₃)
    (ObjectProperty.homMk (t.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
      (perfectSingle R S.X₁)) : perfectSingle R S.X₃ ⟶ (perfectSingle R S.X₁)⟦(1 : ℤ)⟧)
  have hT : T ∈ distTriang (PerfectDerived R) := by
    change (P.ι.mapTriangle.obj T) ∈ distTriang (DerivedCategory (ModuleCat R))
    change Triangle.mk t.mor₁ t.mor₂
      ((t.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app (perfectSingle R S.X₁)) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app (perfectSingle R S.X₁)) ∈ _
    rw [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact DerivedCategory.triangleOfSES_distinguished hS'
  change (FreeAbelianGroup.lift fun M ↦ TriangulatedK0.of (perfectSingle R M))
    (FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ -
      FreeAbelianGroup.of S.X₃) = 0
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  have h := TriangulatedK0.of_distinguished T hT
  change TriangulatedK0.of (perfectSingle R S.X₂) =
    TriangulatedK0.of (perfectSingle R S.X₁) + TriangulatedK0.of (perfectSingle R S.X₃) at h
  rw [h]
  abel

/-- The canonical inverse sends a projective module to its actual degree-zero complex. -/
noncomputable def projectiveK0ToPerfect : ModuleCat.K0.projective R →+ PerfectK0 R :=
  ObjectProperty.GrothendieckGroup.lift
    (fun M ↦ TriangulatedK0.of (perfectSingle R M)) (perfectSingle_relations R)

/-- The inverse computes a projective generator by the degree-zero complex. -/
@[simp]
theorem projectiveK0ToPerfect_of (M : ModuleCat.FiniteProjective R) :
    projectiveK0ToPerfect R (ModuleCat.K0.projectiveOf R M) =
      TriangulatedK0.of (perfectSingle R M) := rfl

private theorem finiteProjective_single_at (M : ModuleCat.FiniteProjective R) (n : ℤ) :
    CochainComplex.IsBoundedFiniteProjective
      ((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) n).obj M.obj) := by
  let L := (HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) n).obj M.obj
  have hterms (i : ℤ) : ModuleCat.finiteProjective R (L.X i) := by
    by_cases hi : i = n
    · subst i
      simpa only [L, HomologicalComplex.single_obj_X_self] using M.property
    · letI : Subsingleton (L.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M.obj i hi)
      exact ModuleCat.finiteProjective_of_subsingleton R _
  exact ⟨⟨n, n, inferInstance, inferInstance⟩,
    fun i ↦ (hterms i).1, fun i ↦ (hterms i).2⟩

private theorem trunc_isBoundedFiniteProjective (L : CochainComplex (ModuleCat R) ℤ)
    [hL : L.IsBoundedFiniteProjective] [L.IsStrictlyLE 0] (n : ℕ) :
    CochainComplex.IsBoundedFiniteProjective
      (L.stupidTrunc (embeddingUpIntGE (Tower.index n))) := by
  let S := L.stupidTrunc (embeddingUpIntGE (Tower.index n))
  apply CochainComplex.IsFiniteProjectiveIn.isBoundedFiniteProjective (a := Tower.index n) (b := 0)
  refine ⟨?_, ?_, ?_⟩
  · infer_instance
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have hindex : Tower.index n ≤ 0 := by simp [Tower.index, FilteredComplex.NegStage.index]
    have hi' : Tower.index n ≤ i := by omega
    exact (L.isZero_of_isStrictlyLE 0 i hi).of_iso
      (CochainComplex.StupidTrunc.activeIso L (Tower.index n) i hi')
  · intro i
    by_cases hi : Tower.index n ≤ i
    · exact (ModuleCat.finiteProjective R).prop_of_iso
        (CochainComplex.StupidTrunc.activeIso L (Tower.index n) i hi).symm
        ⟨hL.finite i, hL.projective i⟩
    · letI : Subsingleton (S.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (Trunc.isZero_X L n i (lt_of_not_ge hi))
      exact ModuleCat.finiteProjective_of_subsingleton R _

private theorem trunc_ι_isIso (L : CochainComplex (ModuleCat R) ℤ)
    (n : ℕ) [L.IsStrictlyGE (Tower.index n)] :
    IsIso (Trunc.ι L n) := by
  letI : ∀ i, IsIso ((Trunc.ι L n).f i) := by
    intro i
    by_cases hi : Tower.index n ≤ i
    · exact Trunc.ι_f_isIso L n i hi
    · have hs : IsZero ((Trunc.obj L n).X i) :=
        Trunc.isZero_X L n i (lt_of_not_ge hi)
      have ht : IsZero (L.X i) :=
        L.isZero_of_isStrictlyGE (Tower.index n) i (lt_of_not_ge hi)
      exact hs.isIso ht ((Trunc.ι L n).f i)
  exact HomologicalComplex.Hom.isIso_of_components _

private noncomputable def termProjective (L : CochainComplex (ModuleCat R) ℤ) [L.IsBoundedFiniteProjective]
    (i : ℤ) : ModuleCat.FiniteProjective R :=
  ⟨L.X i, ⟨inferInstance, inferInstance⟩⟩
private theorem perfectK0_of_iso {X Y : PerfectDerived R} (e : X ≅ Y) :
    TriangulatedK0.of X = TriangulatedK0.of Y := by
  let T₀ := contractibleTriangle X
  have hT₀ : T₀ ∈ distTriang (PerfectDerived R) := contractible_distinguished X
  have hzero : TriangulatedK0.of (0 : PerfectDerived R) = 0 := by
    have h := TriangulatedK0.of_distinguished T₀ hT₀
    change TriangulatedK0.of X = TriangulatedK0.of X + TriangulatedK0.of (0 : PerfectDerived R) at h
    calc
      TriangulatedK0.of (0 : PerfectDerived R) =
          (TriangulatedK0.of X + TriangulatedK0.of (0 : PerfectDerived R)) - TriangulatedK0.of X := by abel
      _ = TriangulatedK0.of X - TriangulatedK0.of X := by rw [← h]
      _ = 0 := by abel
  let T : Triangle (PerfectDerived R) :=
    Triangle.mk e.hom (0 : Y ⟶ (0 : PerfectDerived R))
      (0 : (0 : PerfectDerived R) ⟶ X⟦(1 : ℤ)⟧)
  have hT : T ∈ distTriang (PerfectDerived R) := by
    apply (CategoryTheory.Pretriangulated.Triangle.distinguished_iff_of_isZero₃ T (isZero_zero _)).2
    change IsIso e.hom
    infer_instance
  have h := TriangulatedK0.of_distinguished T hT
  change TriangulatedK0.of Y = TriangulatedK0.of X + TriangulatedK0.of (0 : PerfectDerived R) at h
  rw [hzero] at h
  exact h.symm

private theorem postnikov_y_isPerfect (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] [L.IsStrictlyLE 0] (n : ℕ) :
    (CochainComplex.Brutal.Derived.Postnikov.y L n).IsPerfect := by
  induction n with
  | zero =>
      have hx : (CochainComplex.Brutal.Derived.Postnikov.x L 0).IsPerfect := by
        refine ⟨(HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj (L.X 0),
          Iso.refl _, finiteProjective_single_at R (termProjective R L 0) 0⟩
      exact ObjectProperty.prop_of_iso DerivedCategory.IsPerfect
        (CochainComplex.Brutal.Derived.Postnikov.tower L).baseIso.symm hx
  | succ n ih =>
      have hx : (CochainComplex.Brutal.Derived.Postnikov.x L (n + 1)).IsPerfect := by
        refine ⟨(HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj
            (L.X (Tower.index (n+1))), Iso.refl _,
          finiteProjective_single_at R (termProjective R L (Tower.index (n+1))) 0⟩
      exact DerivedCategory.IsPerfect.obj₁ _
        (CochainComplex.Brutal.Derived.Postnikov.distinguished L n) hx ih
private theorem postnikov_step_class (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] [L.IsStrictlyLE 0]
    (hY : ∀ n : ℕ, (CochainComplex.Brutal.Derived.Postnikov.y L n).IsPerfect)
    (n : ℕ) :
    TriangulatedK0.of
        (⟨CochainComplex.Brutal.Derived.Postnikov.y L (n+1), hY (n+1)⟩ : PerfectDerived R) =
      TriangulatedK0.of
        (⟨CochainComplex.Brutal.Derived.Postnikov.x L (n+1), by
          exact ⟨(HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj
            (L.X (Tower.index (n+1))), Iso.refl _,
            finiteProjective_single_at R (termProjective R L (Tower.index (n+1))) 0⟩⟩ : PerfectDerived R) -
      TriangulatedK0.of
        (⟨CochainComplex.Brutal.Derived.Postnikov.y L n, hY n⟩ : PerfectDerived R) := by
  let P : ObjectProperty (DerivedCategory (ModuleCat R)) := DerivedCategory.IsPerfect
  let t := Triangle.mk
    (CochainComplex.Brutal.Derived.Postnikov.toX L (n+1))
    (CochainComplex.Brutal.Derived.Postnikov.toNext L n)
    (CochainComplex.Brutal.Derived.Postnikov.connecting L n)
  let A : PerfectDerived R := ⟨t.obj₁, hY (n+1)⟩
  let B : PerfectDerived R := ⟨t.obj₂, by
    exact ⟨(HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj
      (L.X (Tower.index (n+1))), Iso.refl _,
      finiteProjective_single_at R (termProjective R L (Tower.index (n+1))) 0⟩⟩
  let C : PerfectDerived R := ⟨t.obj₃, hY n⟩
  let eA : (shiftFunctor (DerivedCategory (ModuleCat R)) (1 : ℤ)).obj t.obj₁ =
      (P.ι ⋙ shiftFunctor (DerivedCategory (ModuleCat R)) (1 : ℤ)).obj A := by rfl
  let T : Triangle (PerfectDerived R) := Triangle.mk
    (ObjectProperty.homMk t.mor₁ : A ⟶ B)
    (ObjectProperty.homMk t.mor₂ : B ⟶ C)
    (ObjectProperty.homMk (t.mor₃ ≫ eqToHom eA ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app A) :
      C ⟶ A⟦(1 : ℤ)⟧)
  have hT : T ∈ distTriang (PerfectDerived R) := by
    change (P.ι.mapTriangle.obj T) ∈ distTriang (DerivedCategory (ModuleCat R))
    change Triangle.mk t.mor₁ t.mor₂
      ((t.mor₃ ≫ eqToHom eA ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app A) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app A) ∈ _
    cases eA
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact CochainComplex.Brutal.Derived.Postnikov.distinguished L n
  have h := TriangulatedK0.of_distinguished T hT
  change TriangulatedK0.of B = TriangulatedK0.of A + TriangulatedK0.of C at h
  have h' : TriangulatedK0.of A = TriangulatedK0.of B - TriangulatedK0.of C := by
    rw [h]
    abel
  dsimp [A, B, C, t] at h'
  exact h'
private noncomputable def altProjectiveSum (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] (n : ℕ) : ModuleCat.K0.projective R :=
  ∑ i ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
    ((n : ℤ) + i).negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L i)

private theorem altProjectiveSum_zero (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] :
    altProjectiveSum R L 0 = ModuleCat.K0.projectiveOf R (termProjective R L 0) := by
  simp [altProjectiveSum]

private theorem altProjectiveSum_succ (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] (n : ℕ) :
    altProjectiveSum R L (n + 1) =
      ModuleCat.K0.projectiveOf R (termProjective R L (-(n+1 : ℤ))) -
        altProjectiveSum R L n := by
  rw [altProjectiveSum, altProjectiveSum]
  simp only [Nat.cast_add, Nat.cast_one]
  have hins : insert (-(n + 1 : ℤ)) (Finset.Icc (-(n : ℤ)) (0 : ℤ)) =
      Finset.Icc (-(n + 1 : ℤ)) (0 : ℤ) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← hins, Finset.sum_insert]
  · have hsum :
        (∑ x ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
          ((n + 1 : ℤ) + x).negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L x)) =
          - ∑ x ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
            ((n : ℤ) + x).negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have harg : (n + 1 : ℤ) + x = ((n : ℤ) + x) + 1 := by ring
      rw [harg, Int.negOnePow_succ]
      exact Units.neg_smul (((n : ℤ) + x).negOnePow)
        (ModuleCat.K0.projectiveOf R (termProjective R L x))
    simp only [add_neg_cancel, Int.negOnePow_zero, one_smul]
    rw [hsum]
    abel
  · simp

private noncomputable def termPerfect (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] (n : ℕ) : PerfectDerived R :=
  perfectSingle R (termProjective R L (Tower.index n))

private theorem alt_class (L : CochainComplex (ModuleCat R) ℤ)
    [L.IsBoundedFiniteProjective] [L.IsStrictlyLE 0]
    (hY : ∀ n : ℕ, (CochainComplex.Brutal.Derived.Postnikov.y L n).IsPerfect)
    (n : ℕ) :
    projectiveK0ToPerfect R (altProjectiveSum R L n) =
      TriangulatedK0.of
        (⟨CochainComplex.Brutal.Derived.Postnikov.y L n, hY n⟩ : PerfectDerived R) := by
  induction n with
  | zero =>
      rw [altProjectiveSum_zero, projectiveK0ToPerfect_of]
      apply perfectK0_of_iso R
      exact ObjectProperty.isoMk _ (CochainComplex.Brutal.Derived.Postnikov.tower L).baseIso.symm
  | succ n ih =>
      rw [altProjectiveSum_succ, map_sub, projectiveK0ToPerfect_of]
      rw [ih]
      exact (postnikov_step_class R L hY n).symm
private theorem shift_one_local (K : PerfectDerived R) :
    TriangulatedK0.of (K⟦(1 : ℤ)⟧) = - TriangulatedK0.of K := by
  let T := (contractibleTriangle K).rotate
  have hT : T ∈ distTriang (PerfectDerived R) := rot_of_distTriang _ (contractible_distinguished K)
  have hz : TriangulatedK0.of (0 : PerfectDerived R) = 0 := by
    have h0 := TriangulatedK0.of_distinguished (contractibleTriangle K)
      (contractible_distinguished K)
    change TriangulatedK0.of K = TriangulatedK0.of K + TriangulatedK0.of (0 : PerfectDerived R) at h0
    calc
      TriangulatedK0.of (0 : PerfectDerived R) =
          (TriangulatedK0.of K + TriangulatedK0.of (0 : PerfectDerived R)) - TriangulatedK0.of K := by abel
      _ = TriangulatedK0.of K - TriangulatedK0.of K := by rw [← h0]
      _ = 0 := by abel
  have h := TriangulatedK0.of_distinguished T hT
  change TriangulatedK0.of (0 : PerfectDerived R) =
    TriangulatedK0.of K + TriangulatedK0.of (K⟦(1 : ℤ)⟧) at h
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

private theorem shift_neg_one_local (K : PerfectDerived R) :
    TriangulatedK0.of (K⟦(-1 : ℤ)⟧) = - TriangulatedK0.of K := by
  have h := shift_one_local R (K⟦(-1 : ℤ)⟧)
  have e := (shiftFunctorAdd' (PerfectDerived R) (-1 : ℤ) 1 0 (by ring)).app K
  have ez := (shiftFunctorZero (PerfectDerived R) ℤ).app K
  have hi : TriangulatedK0.of K =
      TriangulatedK0.of ((K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) := by
    exact perfectK0_of_iso R (ez.symm ≪≫ e)
  have h' : TriangulatedK0.of K = - TriangulatedK0.of (K⟦(-1 : ℤ)⟧) := by
    calc
      TriangulatedK0.of K = TriangulatedK0.of ((K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) := hi
      _ = - TriangulatedK0.of (K⟦(-1 : ℤ)⟧) := by simpa only [Functor.comp_obj] using h
  have hh := congrArg Neg.neg h'
  simpa using hh.symm

private theorem shift_int_local (K : PerfectDerived R) (n : ℤ) :
    TriangulatedK0.of (K⟦n⟧) = n.negOnePow • TriangulatedK0.of K := by
  induction n using Int.induction_on with
  | zero =>
      simpa using perfectK0_of_iso R ((shiftFunctorZero (PerfectDerived R) ℤ).app K)
  | succ n ih =>
      have h := shift_one_local R (K⟦(n : ℤ)⟧)
      have e := (shiftFunctorAdd' (PerfectDerived R) (n : ℤ) 1 (n + 1) rfl).app K
      have hi := perfectK0_of_iso R e
      calc
        TriangulatedK0.of (K⟦(n + 1 : ℤ)⟧) =
            TriangulatedK0.of ((K⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) := hi
        _ = - TriangulatedK0.of (K⟦(n : ℤ)⟧) := by simpa only [Functor.comp_obj] using h
        _ = ((n : ℤ) + 1).negOnePow • TriangulatedK0.of K := by
          rw [ih, Int.negOnePow_succ]
          simp only [Units.neg_smul]
  | pred n ih =>
      have h := shift_neg_one_local R (K⟦(-(n : ℤ))⟧)
      have e := (shiftFunctorAdd' (PerfectDerived R) (-(n : ℤ)) (-1) (-(n : ℤ) - 1) rfl).app K
      have hi := perfectK0_of_iso R e
      calc
        TriangulatedK0.of (K⟦(-(n : ℤ) - 1)⟧) =
            TriangulatedK0.of ((K⟦(-(n : ℤ))⟧)⟦(-1 : ℤ)⟧) := hi
        _ = - TriangulatedK0.of (K⟦(-(n : ℤ))⟧) := by simpa only [Functor.comp_obj] using h
        _ = (-(n : ℤ) - 1).negOnePow • TriangulatedK0.of K := by
          have hsign : (-(n : ℤ) - 1).negOnePow = - ((-(n : ℤ)).negOnePow) := by
            rw [show (-(n : ℤ) - 1) = -((n : ℤ) + 1) by ring,
              Int.negOnePow_neg, Int.negOnePow_succ]
            simp only [Int.negOnePow_neg]
          rw [ih, hsign]
          simp only [Units.neg_smul]


/-- Stupid truncation triangles compute the class of every given bounded finite-projective
representative. No representative is selected in this statement or its data. -/
theorem projectiveK0ToPerfect_eulerCharacteristic
    (L : CochainComplex (ModuleCat R) ℤ) [L.IsBoundedFiniteProjective]
    (K : PerfectDerived R) (e : K.obj ≅ DerivedCategory.Q.obj L) :
    projectiveK0ToPerfect R L.eulerCharacteristic = TriangulatedK0.of K := by
  obtain ⟨a, b, ha, hb⟩ := (inferInstance : L.IsBoundedFiniteProjective).bounded
  let b' : ℤ := max b a
  have hle : L.IsStrictlyLE b' := by
    letI : L.IsStrictlyLE b := hb
    exact CochainComplex.isStrictlyLE_of_le L b b' (le_max_left _ _)
  letI : L.IsStrictlyGE a := ha
  let L' := L⟦b'⟧
  letI : L'.IsBoundedFiniteProjective := inferInstance
  letI : L.IsStrictlyLE b' := hle
  have hL'le : L'.IsStrictlyLE 0 := by
    exact L.isStrictlyLE_shift b' b' 0 (add_zero b')
  let d : ℤ := b' - a
  have hd : 0 ≤ d := by
    dsimp [d, b']
    omega
  let n : ℕ := d.toNat
  have hncast : (n : ℤ) = d := by
    dsimp [n]
    exact Int.toNat_of_nonneg hd
  have hindex : Tower.index n = a - b' := by
    dsimp [Tower.index, FilteredComplex.NegStage.index, n, d]
    omega
  have hL'ge : L'.IsStrictlyGE (Tower.index n) := by
    have h := L.isStrictlyGE_shift a b' (a - b') (by ring)
    simpa [L', hindex] using h
  letI : L'.IsStrictlyGE (Tower.index n) := hL'ge
  letI : IsIso (Trunc.ι L' n) := trunc_ι_isIso R L' n
  let hY : ∀ k : ℕ,
      (CochainComplex.Brutal.Derived.Postnikov.y L' k).IsPerfect :=
    fun k ↦ postnikov_y_isPerfect R L' k
  have hEulerSum :
      L'.eulerCharacteristic =
        ∑ i ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
          i.negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L' i) := by
    simpa only [termProjective] using
      (CochainComplex.eulerCharacteristic_eq_sum_Icc L'
        (a := -(n : ℤ)) (b := (0 : ℤ))
        (by simpa [Tower.index] using hL'ge) hL'le)
  have hAltEuler :
      altProjectiveSum R L' n = (n : ℤ).negOnePow • L'.eulerCharacteristic := by
    unfold altProjectiveSum
    calc
      (∑ i ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
          ((n : ℤ) + i).negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L' i)) =
          ∑ i ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
            (n : ℤ).negOnePow •
              (i.negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L' i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Int.negOnePow_add, smul_smul]
      _ = (n : ℤ).negOnePow •
          (∑ i ∈ Finset.Icc (-(n : ℤ)) (0 : ℤ),
            i.negOnePow • ModuleCat.K0.projectiveOf R (termProjective R L' i)) := by
        exact (Finset.smul_sum).symm
      _ = (n : ℤ).negOnePow • L'.eulerCharacteristic := by rw [hEulerSum]
  have hMapAlt :
      projectiveK0ToPerfect R (altProjectiveSum R L' n) =
        (n : ℤ).negOnePow • projectiveK0ToPerfect R L'.eulerCharacteristic := by
    rw [hAltEuler, Units.smul_def]
    simpa only [Units.smul_def] using
      (AddMonoidHom.map_zsmul (projectiveK0ToPerfect R)
        ((n : ℤ).negOnePow : ℤ) L'.eulerCharacteristic)
  have hYclass :
      projectiveK0ToPerfect R (altProjectiveSum R L' n) =
        TriangulatedK0.of
          (⟨CochainComplex.Brutal.Derived.Postnikov.y L' n, hY n⟩ :
            PerfectDerived R) :=
    alt_class R L' hY n
  have hMapL' :
      projectiveK0ToPerfect R L'.eulerCharacteristic =
        (n : ℤ).negOnePow •
          TriangulatedK0.of
            (⟨CochainComplex.Brutal.Derived.Postnikov.y L' n, hY n⟩ :
              PerfectDerived R) := by
    have h := congrArg (fun z ↦ (n : ℤ).negOnePow • z) hYclass
    rw [hMapAlt] at h
    simpa only [smul_smul, Int.units_mul_self, one_smul] using h
  have hEulerShift := CochainComplex.eulerCharacteristic_shift L b'
  have hMapL :
      projectiveK0ToPerfect R L.eulerCharacteristic =
        b'.negOnePow • projectiveK0ToPerfect R L'.eulerCharacteristic := by
    have h := congrArg (fun z ↦ b'.negOnePow • z)
      (show projectiveK0ToPerfect R L'.eulerCharacteristic =
          b'.negOnePow • projectiveK0ToPerfect R L.eulerCharacteristic from by
        rw [hEulerShift, Units.smul_def]
        simpa only [Units.smul_def] using
          (AddMonoidHom.map_zsmul (projectiveK0ToPerfect R)
            (b'.negOnePow : ℤ) L.eulerCharacteristic))
    simpa only [smul_smul, Int.units_mul_self, one_smul] using h.symm
  have eStage :
      (⟨CochainComplex.Brutal.Derived.Postnikov.y L' n, hY n⟩ : PerfectDerived R) ≅
        K⟦a⟧ := by
    apply ObjectProperty.isoMk _
    let eQ := (shiftFunctor (DerivedCategory (ModuleCat R)) (Tower.index n)).mapIso
      (asIso (DerivedCategory.Q.map (Trunc.ι L' n)))
    let eComm := (DerivedCategory.Q.commShiftIso b').app L
    let eAdd := (shiftFunctorAdd' (DerivedCategory (ModuleCat R)) b'
      (Tower.index n) a (by
        rw [hindex]
        ring)).app (DerivedCategory.Q.obj L)
    let eK := (shiftFunctor (DerivedCategory (ModuleCat R)) a).mapIso e
    let eFull := (ObjectProperty.ι (DerivedCategory.IsPerfect)).commShiftIso a |>.app K
    simpa [CochainComplex.Brutal.Derived.Postnikov.y, eQ, eComm, eAdd, eK,
      eFull, L', Tower.index] using
      (eQ ≪≫ (shiftFunctor (DerivedCategory (ModuleCat R)) (Tower.index n)).mapIso eComm ≪≫
        eAdd.symm ≪≫ eK.symm ≪≫ eFull.symm)
  have hStageClass :
      TriangulatedK0.of
          (⟨CochainComplex.Brutal.Derived.Postnikov.y L' n, hY n⟩ :
            PerfectDerived R) =
        TriangulatedK0.of (K⟦a⟧) :=
    perfectK0_of_iso R eStage
  have hsign : b'.negOnePow * (n : ℤ).negOnePow * a.negOnePow = (1 : ℤˣ) := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    have hsum : b' + (n : ℤ) + a = 2 * b' := by
      rw [hncast]
      ring
    rw [hsum, Int.negOnePow_two_mul]
  rw [hMapL, hMapL', hStageClass, shift_int_local R K a]
  rw [smul_smul, smul_smul, hsign, one_smul]


/-- Every perfect class is in the image of the degree-zero homomorphism. -/
theorem projectiveK0ToPerfect_surjective : Function.Surjective (projectiveK0ToPerfect R) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TriangulatedK0.relations (PerfectDerived R)) x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of K =>
      obtain ⟨L, e, hL⟩ := K.property
      letI := hL
      exact ⟨L.eulerCharacteristic, projectiveK0ToPerfect_eulerCharacteristic R L K e⟩
  | neg a ha =>
      obtain ⟨y, hy⟩ := ha
      exact ⟨-y, by simpa only [map_neg] using congrArg Neg.neg hy⟩
  | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by simp only [map_add, hy, hz]⟩

/-- An Euler invariant supplies a local left inverse only inside this injectivity proof. -/
theorem projectiveK0ToPerfect_injective : Function.Injective (projectiveK0ToPerfect R) := by
  obtain ⟨f⟩ := exists_eulerCharacteristicMap R
  have hf : TriangulatedK0.relations (PerfectDerived R) ≤
      (FreeAbelianGroup.lift f.value).ker := by
    rw [TriangulatedK0.relations, AddSubgroup.closure_le]
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    change (FreeAbelianGroup.lift f.value)
      (FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ -
        FreeAbelianGroup.of T.obj₃) = 0
    simp only [map_sub, FreeAbelianGroup.lift_apply_of]
    rw [f.triangle hT]
    abel
  let g : PerfectK0 R →+ ModuleCat.K0.projective R := TriangulatedK0.lift f.value hf
  have hg : Function.LeftInverse g (projectiveK0ToPerfect R) := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
      (ObjectProperty.GrothendieckGroup.relations (ModuleCat.finiteProjective R)) x
    induction a using FreeAbelianGroup.induction_on with
    | zero => simp
    | of M =>
        change g (projectiveK0ToPerfect R (ModuleCat.K0.projectiveOf R M)) = _
        rw [projectiveK0ToPerfect_of]
        change TriangulatedK0.lift f.value hf (TriangulatedK0.of (perfectSingle R M)) = _
        rw [TriangulatedK0.lift_of]
        apply f.representative
        exact ⟨(HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj,
          Iso.refl _, finiteProjective_single R M,
          (finiteProjective_single_eulerCharacteristic R M).symm⟩
    | neg a ha => simpa only [map_neg] using congrArg Neg.neg ha
    | add a b ha hb => simp only [map_add, ha, hb]
  exact hg.injective

/-- The specified degree-zero homomorphism is bijective. -/
theorem projectiveK0ToPerfect_bijective : Function.Bijective (projectiveK0ToPerfect R) :=
  ⟨projectiveK0ToPerfect_injective R, projectiveK0ToPerfect_surjective R⟩

/-- Named invertibility of the fixed degree-zero homomorphism; no arbitrary iso is chosen. -/
theorem projectiveK0ToPerfect_isIso :
    IsIso (AddCommGrpCat.ofHom (projectiveK0ToPerfect R)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (projectiveK0ToPerfect_bijective R)

/-- The forward comparison is the unique inverse of the specified degree-zero homomorphism. -/
noncomputable def perfectK0ToProjective : PerfectK0 R →+ ModuleCat.K0.projective R :=
  letI := projectiveK0ToPerfect_isIso R
  (inv (AddCommGrpCat.ofHom (projectiveK0ToPerfect R))).hom

/-- The degree-zero homomorphism is a left inverse of the forward comparison. -/
theorem projectiveK0ToPerfect_leftInverse :
    Function.LeftInverse (projectiveK0ToPerfect R) (perfectK0ToProjective R) := by
  letI := projectiveK0ToPerfect_isIso R
  intro x
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (AddCommGrpCat.ofHom
    (projectiveK0ToPerfect R))) x

/-- The degree-zero homomorphism is a right inverse of the forward comparison. -/
theorem projectiveK0ToPerfect_rightInverse :
    Function.RightInverse (projectiveK0ToPerfect R) (perfectK0ToProjective R) := by
  letI := projectiveK0ToPerfect_isIso R
  intro x
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (AddCommGrpCat.ofHom
    (projectiveK0ToPerfect R))) x

/-- Euler characteristic is the forward comparison on the class of the input object. -/
noncomputable def perfectEulerCharacteristic (K : PerfectDerived R) :
    ModuleCat.K0.projective R :=
  perfectK0ToProjective R (TriangulatedK0.of K)

@[simp]
theorem perfectK0ToProjective_of (K : PerfectDerived R) :
    perfectK0ToProjective R (TriangulatedK0.of K) = perfectEulerCharacteristic R K := rfl

/-- Every specified bounded finite-projective representative computes the Euler characteristic. -/
theorem perfectEulerCharacteristic_representative
    (L : CochainComplex (ModuleCat R) ℤ) [L.IsBoundedFiniteProjective]
    (K : PerfectDerived R) (e : K.obj ≅ DerivedCategory.Q.obj L) :
    perfectEulerCharacteristic R K = L.eulerCharacteristic := by
  rw [perfectEulerCharacteristic, ← projectiveK0ToPerfect_eulerCharacteristic R L K e]
  exact projectiveK0ToPerfect_rightInverse R _

/-- The Euler characteristic is an Euler value, with witnesses obtained only in Prop. -/
theorem perfectEulerCharacteristic_isValue (K : PerfectDerived R) :
    IsEulerCharacteristicValue R K (perfectEulerCharacteristic R K) := by
  obtain ⟨L, e, hL⟩ := K.property
  letI := hL
  exact ⟨L, e, hL, perfectEulerCharacteristic_representative R L K e⟩

/-- Every Euler invariant agrees with the canonical comparison on objects. -/
theorem perfectEulerCharacteristic_eq (f : EulerCharacteristicMap R) (K : PerfectDerived R) :
    perfectEulerCharacteristic R K = f.value K :=
  (f.representative K _ (perfectEulerCharacteristic_isValue R K)).symm

/-- The canonical Euler class respects distinguished-triangle relations. -/
theorem perfectEulerCharacteristic_relations :
    TriangulatedK0.relations (PerfectDerived R) ≤
      (FreeAbelianGroup.lift (perfectEulerCharacteristic R)).ker := by
  rw [TriangulatedK0.relations, AddSubgroup.closure_le]
  rintro _ ⟨⟨T, hT⟩, rfl⟩
  change (FreeAbelianGroup.lift (perfectEulerCharacteristic R))
    (FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ -
      FreeAbelianGroup.of T.obj₃) = 0
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  have h := TriangulatedK0.of_distinguished T hT
  have hrel : perfectEulerCharacteristic R T.obj₂ =
      perfectEulerCharacteristic R T.obj₁ + perfectEulerCharacteristic R T.obj₃ := by
    rw [← perfectK0ToProjective_of R T.obj₂, ← perfectK0ToProjective_of R T.obj₁,
      ← perfectK0ToProjective_of R T.obj₃]
    simpa only [map_add] using congrArg (perfectK0ToProjective R) h
  rw [hrel]
  abel

/-- Degree-zero normalization follows from the representative formula. -/
theorem perfectEulerCharacteristic_degreeZero
    (M : ModuleCat.FiniteProjective R) (K : PerfectDerived R)
    (e : K.obj ≅ (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj) :
    perfectEulerCharacteristic R K = ModuleCat.K0.projectiveOf R M := by
  letI := finiteProjective_single R M
  exact (perfectEulerCharacteristic_representative R
    ((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M.obj) K e).trans
    (finiteProjective_single_eulerCharacteristic R M)

/-- The canonical comparison pairs the explicit degree-zero homomorphism with its unique inverse. -/
noncomputable def canonicalK0Comparison : K0Comparison R where
  map := perfectK0ToProjective R
  inverse := projectiveK0ToPerfect R
  left_inverse := projectiveK0ToPerfect_leftInverse R
  right_inverse := projectiveK0ToPerfect_rightInverse R

/-- Lemma 15.120.2 (0FCU): the perfect-derived K₀ group is additively equivalent to the
projective-module K₀ group, with the explicit alternating-sum and degree-zero maps. -/
@[stacks 0FCU "Lemma 15.120.2, perfect-derived K₀ comparison"]
theorem exists_K0Comparison : Nonempty (K0Comparison R) :=
  ⟨canonicalK0Comparison R⟩

end CategoryTheory

end
