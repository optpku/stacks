module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle

/-- Reversing an index in a rank-`q + 1` projective-bundle Chern relation makes every
summand have degree `k - 1`. -/
theorem chernRelationGrade (k : ℤ) (q : ℕ) (i : Fin (q + 2)) :
    (k - (i.rev : ℕ)) + (q : ℤ) - (i : ℕ) = k - 1 := sorry

/-- The projective-bundle relation for a finite family of Chern-cap values.
This is the common owner for the intrinsic structure and cycle-level predicates.
In rank zero the relation is vacuous; the only value is fixed by normalization. -/
def ChernClassCapRelation
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (a : (j : Fin (r + 1)) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k - (j : ℕ))) : Prop :=
  match r, hE with
  | 0, hE =>
      @Formula.formulaMap S X P inferInstance δ inferInstance p inferInstance
        E 0 hE π hπ k (fun i ↦ Fin.elim0 i) = 0
  | q + 1, hE =>
      ∑ i : Fin (q + 2),
        (-1 : ℤ) ^ (i : ℕ) •
          @reindex P
            (@LocallyOfFiniteType.isLocallyNoetherian _ _ (π ≫ p)
              (Formula.locallyOfFiniteTypeComp hπ p (q + 1)) inferInstance)
            (@Scheme.Hom.relativeDimensionFunction _ _ (π ≫ p)
              (Formula.locallyOfFiniteTypeComp hπ p (q + 1)) δ)
            (@instIsDimensionFunctionRelativeDimensionFunction _ _ (π ≫ p)
              inferInstance (Formula.locallyOfFiniteTypeComp hπ p (q + 1)) δ inferInstance)
            ((k - (i.rev : ℕ)) + (q : ℤ) - (i : ℕ)) (k - 1)
            (chernRelationGrade k q i)
            (@Formula.pullbackThenC1PowerCap S X P inferInstance δ inferInstance
              p inferInstance E q hE π hπ
              (k - (i.rev : ℕ)) (i : ℕ) (a i.rev)) = 0

/-- The common relation is precisely the alternating sum of the canonical Chern terms. -/
theorem chernClassCapRelation_iff
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (a : (j : Fin (r + 1)) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k - (j : ℕ))) :
    ChernClassCapRelation δ p E r π hπ k a ↔
      ∑ i : Fin (r + 1), (-1 : ℤ) ^ (i : ℕ) •
        Formula.chernTerm δ p E r π hπ k i.rev (a i.rev) = 0 := by
  cases r with
  | zero => simp [ChernClassCapRelation, Formula.formulaMap, Formula.chernTerm,
      AddMonoidHom.zero_apply] <;> rfl
  | succ q =>
      have term (i : Fin (q + 2)) (s : ℕ) (hs : s = (i : ℕ))
          (h : (k - (i.rev : ℕ)) + (q : ℤ) - s = k - 1) :
          Formula.reindex δ p E (q + 1) π hπ h
              (Formula.pullbackThenC1PowerCap δ p E q π hπ
                (k - (i.rev : ℕ)) s (a i.rev)) =
            Formula.reindex δ p E (q + 1) π hπ (chernRelationGrade k q i)
              (Formula.pullbackThenC1PowerCap δ p E q π hπ
                (k - (i.rev : ℕ)) (i : ℕ) (a i.rev)) := by
        subst s
        rfl
      dsimp only [ChernClassCapRelation, Formula.chernTerm]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      apply iff_of_eq
      apply congrArg (fun z => z = 0)
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z)
        (term i (i.rev.rev : ℕ) (congrArg Fin.val (Fin.rev_rev i)) _).symm

/-- A normalized finite family of Chern-cap values for a given cycle and representation. -/
def IsChernClassCapValue
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k)
    (a : (j : Fin (r + 1)) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k - (j : ℕ))) : Prop :=
  a 0 = @AlgebraicGeometry.ChowGroup.reindex X
      (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k (k - (0 : ℕ))
      (sub_zero k).symm
      (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k α) ∧
    ChernClassCapRelation δ p E r π hπ k a

/-- A degree-`k` cycle and a represented projective bundle of a rank-`r` finite locally
free module determine a unique normalized family of Chow classes satisfying the signed
tautological Chern relation. -/
theorem existsUniqueChernClassCap
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k) :
    ∃! αs : (j : Fin (r + 1)) →
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k - (j : ℕ)),
      IsChernClassCapValue δ p E r π hπ k α αs := sorry

end AlgebraicGeometry.ChowGroup.ProjectiveBundle
