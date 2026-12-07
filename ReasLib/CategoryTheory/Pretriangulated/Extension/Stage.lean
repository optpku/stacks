module

public import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure
public import ReasLib.CategoryTheory.Pretriangulated.Extension.Coproduct

@[expose] public section

/-!
# Additive Extension Stages

This leaf packages finite iterated extensions of the additive closure of an
object property.  The natural-number-indexed construction is the primary
owner; the positive-indexed stage is the source-facing reindexing.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- Additive closure preserves stability under integer shifts. -/
@[stacks 0FX4]
instance additiveClosure_isStableUnderShift (P : ObjectProperty C)
    [P.IsStableUnderShift ℤ] :
    P.additiveClosure.IsStableUnderShift ℤ := by
  constructor
  intro n
  constructor
  intro X hX
  induction hX with
  | of_mem X hX =>
      exact .of_mem _ (P.le_shift n _ hX)
  | of_isoClosure e hX ih =>
      exact .of_isoClosure ((shiftFunctor C n).mapIso e) ih
  | of_colimitPresentation pres h ih =>
      exact .of_colimitPresentation (pres.map (shiftFunctor C n)) ih

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `n`-fold additive extension stage, where `n` counts extension operations. -/
@[stacks 0FX4]
abbrev additiveExtensionStageNat (P : ObjectProperty C) (n : ℕ) : ObjectProperty C :=
  (P.additiveClosure.extensionProductIter n).retractClosure

/-- The positive source-facing additive extension stage, indexed so that stage `1` has no
extension operation. -/
@[stacks 0FX4]
abbrev additiveExtensionStage (P : ObjectProperty C) (n : ℕ+) : ObjectProperty C :=
  additiveExtensionStageNat P n.natPred

/-- The first positive additive extension stage is the retract closure of the additive closure. -/
@[stacks 0FX4]
theorem additiveExtensionStage_one (P : ObjectProperty C) :
    additiveExtensionStage P 1 = P.additiveClosure.retractClosure := by
  change additiveExtensionStageNat P 0 = _
  simp [additiveExtensionStageNat]

/-- Additive extension stages are monotone in their generating object property. -/
theorem additiveExtensionStageNat_monotone {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    additiveExtensionStageNat P n ≤ additiveExtensionStageNat Q n := by
  apply monotone_retractClosure
  have h : P.additiveClosure ≤ Q.additiveClosure :=
    colimitsClosure_monotone (J := fun n : ℕ ↦ Discrete (Fin n)) hPQ
  exact monotone_extensionProductIter h n

/-- Positive additive extension stages are monotone in their generating object property. -/
@[stacks 0FX4]
theorem additiveExtensionStage_monotone {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ+) :
    additiveExtensionStage P n ≤ additiveExtensionStage Q n := by
  exact additiveExtensionStageNat_monotone hPQ n.natPred

/-- Shift stability passes to natural-number-indexed additive extension stages. -/
instance additiveExtensionStageNat_isStableUnderShift (P : ObjectProperty C)
    [P.IsStableUnderShift ℤ] (n : ℕ) :
    (additiveExtensionStageNat P n).IsStableUnderShift ℤ := by
  dsimp [additiveExtensionStageNat]
  infer_instance

/-- Shift stability passes to positive additive extension stages. -/
@[stacks 0FX4]
instance additiveExtensionStage_isStableUnderShift (P : ObjectProperty C)
    [P.IsStableUnderShift ℤ] (n : ℕ+) :
    (additiveExtensionStage P n).IsStableUnderShift ℤ := by
  dsimp [additiveExtensionStage]
  infer_instance

private theorem stage_coproducts_of_biprod (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ (X Y : C), P X → P Y → P (X ⊞ Y)) :
    P.IsClosedUnderBinaryCoproducts := by
  constructor
  rintro X ⟨p⟩
  refine P.prop_of_iso ?_
    (h _ _ (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))
  exact (biprod.isoCoprod _ _) ≪≫
    IsColimit.coconePointUniqueUpToIso (coprodIsCoprod _ _)
      ((IsColimit.precomposeHomEquiv (diagramIsoPair p.diag).symm _).2 p.isColimit)

private theorem stage_extensionProduct_coproducts (P Q : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderBinaryCoproducts] [Q.IsClosedUnderBinaryCoproducts] :
    (extensionProduct P Q).IsClosedUnderBinaryCoproducts := by
  apply stage_coproducts_of_biprod
  intro X X' hX hX'
  obtain ⟨A, B, f, g, k, hT, hA, hB⟩ := hX
  obtain ⟨A', B', f', g', k', hT', hA', hB'⟩ := hX'
  let T : WalkingPair → Triangle C := pairFunction (Triangle.mk f g k) (Triangle.mk f' g' k')
  have hdist : productTriangle T ∈ distTriang C :=
    productTriangle_distinguished T (fun j ↦ by cases j <;> assumption)
  let e (π : Triangle C → C) :
      (∏ᶜ fun j ↦ π (T j)) ≅ π (T .left) ⊞ π (T .right) :=
    (Pi.mapIso (fun j ↦ by cases j <;> exact Iso.refl _)) ≪≫ (biprod.isoProd _ _).symm
  apply (extensionProduct P Q).prop_of_iso (e (fun T ↦ T.obj₂))
  refine ⟨_, _, _, _, _, hdist, ?_, ?_⟩
  · exact P.prop_of_iso (e (fun T ↦ T.obj₁)).symm
      (P.prop_of_isColimit_binaryCofan (BinaryBiproduct.isColimit _ _) hA hA')
  · exact Q.prop_of_iso (e (fun T ↦ T.obj₃)).symm
      (Q.prop_of_isColimit_binaryCofan (BinaryBiproduct.isColimit _ _) hB hB')

private theorem stage_retractClosure_coproducts (P : ObjectProperty C)
    [P.IsClosedUnderBinaryCoproducts] :
    P.retractClosure.IsClosedUnderBinaryCoproducts := by
  apply stage_coproducts_of_biprod
  rintro X Y ⟨X', hX', ⟨rX⟩⟩ ⟨Y', hY', ⟨rY⟩⟩
  refine ⟨X' ⊞ Y',
    P.prop_of_isColimit_binaryCofan (BinaryBiproduct.isColimit _ _) hX' hY', ⟨?_⟩⟩
  exact
    { i := biprod.map rX.i rY.i
      r := biprod.map rX.r rY.r
      retract := by ext <;> simp }

/-- Natural-number-indexed additive extension stages are closed under binary coproducts. -/
instance additiveExtensionStageNat_isClosedUnderBinaryCoproducts
    (P : ObjectProperty C) (n : ℕ) :
    (additiveExtensionStageNat P n).IsClosedUnderBinaryCoproducts := by
  have hbase : P.additiveClosure.IsClosedUnderBinaryCoproducts := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin WalkingPair
    letI : P.additiveClosure.IsClosedUnderColimitsOfShape (Discrete (Fin m)) :=
      P.instIsClosedUnderColimitsOfShapeColimitsClosure (fun m : ℕ ↦ Discrete (Fin m)) m
    exact IsClosedUnderColimitsOfShape.of_equivalence (Discrete.equivalence e.symm)
  have hiter : ∀ m : ℕ,
      (P.additiveClosure.extensionProductIter m).IsClosedUnderBinaryCoproducts := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m hm =>
        letI := hm
        letI : (P.additiveClosure.extensionProductIter m).IsClosedUnderIsomorphisms := by
          cases m with
          | zero => exact inferInstanceAs P.additiveClosure.IsClosedUnderIsomorphisms
          | succ m => rw [extensionProductIter_succ]; infer_instance
        rw [extensionProductIter_succ]
        letI := hbase
        exact stage_extensionProduct_coproducts _ _
  letI := hiter n
  exact stage_retractClosure_coproducts _

/-- Positive additive extension stages are closed under binary coproducts. -/
@[stacks 0FX4]
instance additiveExtensionStage_isClosedUnderBinaryCoproducts
    (P : ObjectProperty C) (n : ℕ+) :
    (additiveExtensionStage P n).IsClosedUnderBinaryCoproducts := by
  dsimp [additiveExtensionStage]
  infer_instance

/-- An object of `P` belongs to the retract closure of the additive closure of `P`. -/
theorem mem_additiveClosure_retractClosure_of_mem (P : ObjectProperty C) {X : C} (hX : P X) :
    P.additiveClosure.retractClosure X := by
  exact P.additiveClosure.prop_retractClosure (P.le_colimitsClosure _ _ hX) (Retract.refl _)

/-- Every natural-number-indexed additive extension stage lies in any retract-stable,
finite-coproduct-closed property that is closed under middle terms of distinguished triangles. -/
theorem additiveExtensionStageNat_le_of_le {P Q : ObjectProperty C}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteCoproducts]
    [Q.IsTriangulatedClosed₂] (hPQ : P ≤ Q) (n : ℕ) :
    additiveExtensionStageNat P n ≤ Q := by
  letI : Q.IsClosedUnderIsomorphisms :=
    IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms Q
  change (P.additiveClosure.extensionProductIter n).retractClosure ≤ Q
  rw [retractClosure_le_iff]
  apply extensionProductIter_le_of_isTriangulatedClosed₂
  exact (additiveClosure_le_iff).2 hPQ

/-- Every positive additive extension stage lies in any retract-stable,
finite-coproduct-closed property that is closed under middle terms of distinguished triangles. -/
@[stacks 0FX4]
theorem additiveExtensionStage_le_of_le {P Q : ObjectProperty C}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteCoproducts]
    [Q.IsTriangulatedClosed₂] (hPQ : P ≤ Q) (n : ℕ+) :
    additiveExtensionStage P n ≤ Q := by
  exact additiveExtensionStageNat_le_of_le hPQ n.natPred

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Composing a natural-number-indexed stage with one further block of extensions is the retract
closure of the extension product of the two stages. -/
@[stacks 0FX4]
theorem additiveExtensionStageNat_succ_add (P : ObjectProperty C) (n m : ℕ) :
    additiveExtensionStageNat P (n.succ + m) =
      (extensionProduct (additiveExtensionStageNat P n)
        (additiveExtensionStageNat P m)).retractClosure := by
  change (P.additiveClosure.extensionProductIter (n.succ + m)).retractClosure = _
  rw [extensionProductIter_add (P := P.additiveClosure)
    (h := Nat.succ_eq_add_one n)]
  exact (retractClosure_extensionProduct_retractClosure_retractClosure _ _).symm

/-- Addition of positive additive extension stages is the retract closure of the extension
product of the two stages. -/
@[stacks 0FX4]
theorem additiveExtensionStage_add (P : ObjectProperty C) (n m : ℕ+) :
    additiveExtensionStage P (n + m) =
      (extensionProduct (additiveExtensionStage P n) (additiveExtensionStage P m)).retractClosure := by
  have hnm : (n + m).natPred = n.natPred.succ + m.natPred := by
    simp only [PNat.natPred, PNat.add_coe]
    have hn : 0 < (n : ℕ) := n.2
    have hm : 0 < (m : ℕ) := m.2
    omega
  change additiveExtensionStageNat P (n + m).natPred = _
  rw [hnm]
  simpa [additiveExtensionStage] using
    (additiveExtensionStageNat_succ_add P n.natPred m.natPred)

end

end CategoryTheory.ObjectProperty
