module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fin.Rev
public import ReasLib.AlgebraicGeometry.ChernClass.Theory

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

/-- The projective-bundle equivalence derived from a cohomology theory and Stacks 0FI4 (4).
This replaces the former independent context structure: its first Chern class and
bijectivity proof are supplied by the theory, and no additional data are stored. -/
def ProjectiveBundleContext
    {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
    {A : Cᵒᵖ ⥤ RingCat.{x}}
    {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
    [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade)
    (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) :
    (Fin r → A.obj (Opposite.op X)) ≃
      A.obj (Opposite.op (S.projectiveBundle X E)) :=
  S.projectiveBundleEquiv X E r h_E

namespace ProjectiveBundleContext

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
  {A : Cᵒᵖ ⥤ RingCat.{x}}
  {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
  [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade)
  (X : C)
  (E : ObjectProperty.FullSubcategory
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
  (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj)

/-- The former context operation, now obtained from the theory's additive Picard map. -/
def firstChernClass (Y : C) (L : (toScheme.obj Y).Modules)
    (hL : Scheme.Modules.Invertible L) : A.obj (Opposite.op Y) :=
  S.firstChernClass Y (@Scheme.Modules.picardClass (toScheme.obj Y) L hL)

/-- The former context property is exactly Stacks 0FI4 (4) of the supplied theory. -/
theorem projectiveBundleMap_bijective
    (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) :
    Function.Bijective fun a : Fin r → A.obj (Opposite.op X) ↦
      ∑ i : Fin r,
        (S.firstChernClass (S.projectiveBundle X E)
          (tautologicalPicardClass
            (toScheme.map (S.projectiveBundleProjection X E)) E.obj
            (S.projectiveBundleRepresentation X E)) :
              A.obj (Opposite.op (S.projectiveBundle X E))) ^ i.1 *
          A.map (S.projectiveBundleProjection X E).op (a i) :=
  S.projectiveBundleMap_bijective X E r h_E

/-- Compatibility name for the equivalence computed by the theory. -/
def projectiveBundleEquiv := ProjectiveBundleContext S X E r h_E

/-- The derived equivalence has the specified projective-bundle formula. -/
theorem projectiveBundleEquiv_apply (a : Fin r → A.obj (Opposite.op X)) :
    projectiveBundleEquiv S X E r h_E a =
      ∑ i : Fin r,
        firstChernClass S (S.projectiveBundle X E)
          (Scheme.ProjectiveBundle.tautologicalSheaf
            (toScheme.map (S.projectiveBundleProjection X E))
            (S.projectiveBundleRepresentation X E))
          (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible
            (toScheme.map (S.projectiveBundleProjection X E))
            (S.projectiveBundleRepresentation X E)) ^ i.1 *
          A.map (S.projectiveBundleProjection X E).op (a i) := rfl

/-- The class `c₁(𝒪_P(1))` obtained from the theory on the chosen projective bundle. -/
def tautologicalFirstChernClass : A.obj (Opposite.op (S.projectiveBundle X E)) :=
  firstChernClass S (S.projectiveBundle X E)
    (Scheme.ProjectiveBundle.tautologicalSheaf
      (toScheme.map (S.projectiveBundleProjection X E))
      (S.projectiveBundleRepresentation X E))
    (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible
      (toScheme.map (S.projectiveBundleProjection X E))
      (S.projectiveBundleRepresentation X E))

/-- The tautological first Chern class applies the theory's Picard map to `𝒪_P(1)`. -/
theorem tautologicalFirstChernClass_def :
    tautologicalFirstChernClass S X E =
      (S.firstChernClass (S.projectiveBundle X E)
        (tautologicalPicardClass
          (toScheme.map (S.projectiveBundleProjection X E)) E.obj
          (S.projectiveBundleRepresentation X E)) :
        A.obj (Opposite.op (S.projectiveBundle X E))) := rfl

/-- The signed projective-bundle coordinates of the negative top power of
`c₁(𝒪_P(1))`. -/
def signedChernCoordinates : Fin r → A.obj (Opposite.op X) :=
  (projectiveBundleEquiv S X E r h_E).symm
    (-((-1 : A.obj (Opposite.op (S.projectiveBundle X E))) ^ r *
      tautologicalFirstChernClass S X E ^ r))

/-- Applying the projective-bundle equivalence to the signed Chern coordinates gives the
negative top power of `c₁(𝒪_P(1))`. -/
theorem projectiveBundleEquiv_signedChernCoordinates :
    projectiveBundleEquiv S X E r h_E (signedChernCoordinates S X E r h_E) =
      -((-1 : A.obj (Opposite.op (S.projectiveBundle X E))) ^ r *
        tautologicalFirstChernClass S X E ^ r) :=
  (projectiveBundleEquiv S X E r h_E).apply_symm_apply _

/-- The tautological class commutes with every cohomology class, including in a
noncommutative theory. -/
theorem tautologicalFirstChernClass_commute
    (a : A.obj (Opposite.op (S.projectiveBundle X E))) :
    Commute (tautologicalFirstChernClass S X E) a :=
  S.firstChernClass_central _ _ a

/-- Uniqueness of projective-bundle coordinates transports the centrality of the
signed top power to each of its coordinates. -/
theorem signedChernCoordinates_mem_center (i : Fin r) :
    signedChernCoordinates S X E r h_E i ∈ Subring.center (A.obj (Opposite.op X)) := by
  classical
  apply Subring.mem_center_iff.mpr
  intro a
  have hleft :
      projectiveBundleEquiv S X E r h_E
        (fun j ↦ a * signedChernCoordinates S X E r h_E j) =
      A.map (S.projectiveBundleProjection X E).op a *
        projectiveBundleEquiv S X E r h_E (signedChernCoordinates S X E r h_E) := by
    rw [projectiveBundleEquiv_apply, projectiveBundleEquiv_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change tautologicalFirstChernClass S X E ^ j.1 *
      (A.map (S.projectiveBundleProjection X E).op
        (a * signedChernCoordinates S X E r h_E j)) = _
    simp only [map_mul]
    rw [← mul_assoc, ((tautologicalFirstChernClass_commute S X E
      (A.map (S.projectiveBundleProjection X E).op a)).pow_left j.1).eq, mul_assoc]
    rfl
  have hright :
      projectiveBundleEquiv S X E r h_E
        (fun j ↦ signedChernCoordinates S X E r h_E j * a) =
      projectiveBundleEquiv S X E r h_E (signedChernCoordinates S X E r h_E) *
        A.map (S.projectiveBundleProjection X E).op a := by
    rw [projectiveBundleEquiv_apply, projectiveBundleEquiv_apply, Finset.sum_mul]
    simp only [map_mul, mul_assoc]
  apply congrFun ((projectiveBundleEquiv S X E r h_E).injective ?_) i
  simp only [hleft, hright, projectiveBundleEquiv_signedChernCoordinates]
  exact (((Commute.neg_one_left _).pow_left r).mul_left
    ((tautologicalFirstChernClass_commute S X E _).pow_left r)).neg_left.symm.eq

/-- The Chern classes `c^A_j(E)` determined by Stacks 0FI4 (4), with `c^A_0(E) = 1`. -/
def chernClass : Fin (r + 1) → A.obj (Opposite.op X) :=
  Fin.cons 1 fun (j : Fin r) ↦
    (-1 : A.obj (Opposite.op X)) ^ (Fin.rev j).1 *
      signedChernCoordinates S X E r h_E (Fin.rev j)

/-- The degree-zero Chern class determined by the projective-bundle formula is `1`. -/
theorem chernClass_zero : chernClass S X E r h_E 0 = 1 := rfl

/-- All projective-bundle Chern coefficients are central. -/
theorem chernClass_mem_center (i : Fin (r + 1)) :
    chernClass S X E r h_E i ∈ Subring.center (A.obj (Opposite.op X)) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (Subring.center _).one_mem
  · change (-1 : A.obj (Opposite.op X)) ^ (Fin.rev j).1 *
      signedChernCoordinates S X E r h_E (Fin.rev j) ∈ Subring.center _
    exact (Subring.center _).mul_mem
      ((Subring.center _).pow_mem ((Subring.center _).neg_mem (Subring.center _).one_mem) _)
      (signedChernCoordinates_mem_center S X E r h_E _)

/-- Stacks 0FI6: the alternating projective-bundle relation for the Chern classes
constructed from the theory's axiom 0FI4 (4). -/
theorem chernClass_relation :
    ∑ i : Fin (r + 1),
      (-1 : A.obj (Opposite.op (S.projectiveBundle X E))) ^ i.1 *
        tautologicalFirstChernClass S X E ^ i.1 *
          A.map (S.projectiveBundleProjection X E).op
            (chernClass S X E r h_E (Fin.rev i)) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.rev_last, chernClass_zero, map_one, mul_one, Fin.val_last]
  have hsum :
      (∑ i : Fin r,
        (-1 : A.obj (Opposite.op (S.projectiveBundle X E))) ^ i.castSucc.1 *
          tautologicalFirstChernClass S X E ^ i.castSucc.1 *
            A.map (S.projectiveBundleProjection X E).op
              (chernClass S X E r h_E (Fin.rev i.castSucc))) =
        projectiveBundleEquiv S X E r h_E (signedChernCoordinates S X E r h_E) := by
    rw [projectiveBundleEquiv_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fin.rev_castSucc, chernClass, Fin.cons_succ, Fin.rev_rev,
      map_mul, map_pow, map_neg, map_one, Fin.val_castSucc]
    rcases neg_one_pow_eq_or (A.obj (Opposite.op (S.projectiveBundle X E))) i.1 with h | h <;>
      simp [h, tautologicalFirstChernClass]
  rw [hsum, projectiveBundleEquiv_signedChernCoordinates]
  exact neg_add_cancel _

end ProjectiveBundleContext

namespace CohomologyTheory

/-- Derive the projective-bundle construction directly from axiom 0FI4 (4). -/
def projectiveBundleContext := @ProjectiveBundleContext


section CanonicalBranchCoefficients

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
  {A : Cᵒᵖ ⥤ RingCat.{x}}
  {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
  [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme}
  (S : CohomologyTheory toScheme D A Agrade)

/-- The degree `i` coefficient on a constant-rank branch, extended by zero above rank.
In rank zero this is exactly the sequence `(1, 0, 0, …)`. -/
def chernBranchCoeff (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) (i : ℕ) :
    A.obj (Opposite.op X) :=
  if hi : i < r + 1 then ProjectiveBundleContext.chernClass S X E r h ⟨i, hi⟩ else 0

@[simp] theorem chernBranchCoeff_zero (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) :
    S.chernBranchCoeff X E r h 0 = 1 := by
  simp [chernBranchCoeff, ProjectiveBundleContext.chernClass_zero]

@[simp] theorem chernBranchCoeff_above (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) (i : ℕ) (hi : r < i) :
    S.chernBranchCoeff X E r h i = 0 := by
  simp [chernBranchCoeff, show ¬i < r + 1 from Nat.not_lt.mpr hi]

/-- The rank-zero branch has total Chern class one, also when the base is nonempty. -/
@[simp] theorem chernBranchCoeff_rank_zero (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (h : Scheme.Modules.IsFiniteLocallyFreeOfRank 0 E.obj) (i : ℕ) :
    S.chernBranchCoeff X E 0 h i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp
  | succ i => simp [chernBranchCoeff]

/-- Extending by zero preserves centrality, including rank-zero branches. -/
theorem chernBranchCoeff_mem_center (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) (i : ℕ) :
    S.chernBranchCoeff X E r h i ∈ Subring.center (A.obj (Opposite.op X)) := by
  unfold chernBranchCoeff
  split
  · exact ProjectiveBundleContext.chernClass_mem_center S X E r h _
  · exact (Subring.center _).zero_mem

end CanonicalBranchCoefficients

end CohomologyTheory

end AlgebraicGeometry.ChernClass
