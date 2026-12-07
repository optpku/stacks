module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Fintype.Sum
public import ReasLib.AlgebraicTopology.SimplicialSet.Objwise
public import ReasLib.AlgebraicTopology.SimplicialSet.Dimension
public import ReasLib.CategoryTheory.Limits.FunctorCategory.Pointwise.Pushout

/-!
# Pushouts of simplicial sets

This file records closure properties of simplicial-set pushouts that follow degreewise from
pushouts of types. The statements use the canonical pushout in the functor category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u

namespace SSet

namespace evaluation

/-- Evaluation of a simplicial-set pushout is canonically isomorphic to the corresponding
type-theoretic pushout. -/
@[stacks 016W "evaluation to the type-theoretic pushout"]
noncomputable def pushoutIso {U V W : SSet.{u}}
    (a : U ⟶ V) (b : U ⟶ W) (Δ : SimplexCategoryᵒᵖ) :
    (pushout a b).obj Δ ≅ Types.Pushout (a.app Δ) (b.app Δ) :=
  FunctorCategory.evaluation.pushoutIso a b Δ ≪≫
    IsColimit.coconePointUniqueUpToIso
      (pushout.isColimit (a.app Δ) (b.app Δ))
      (Types.Pushout.isColimitCocone (a.app Δ) (b.app Δ))

namespace pushoutIso

set_option backward.isDefEq.respectTransparency false

/-- The inverse pointwise pushout comparison sends the explicit left inclusion to the evaluated
left simplicial pushout inclusion. -/
theorem inl_inv {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (Δ : SimplexCategoryᵒᵖ) :
    Types.Pushout.inl (a.app Δ) (b.app Δ) ≫ (pushoutIso a b Δ).inv =
      (pushout.inl a b).app Δ := by
  simp only [pushoutIso, FunctorCategory.evaluation.pushoutIso,
    FunctorCategory.evaluation.colimitIso, Iso.trans_inv]
  erw [← Category.assoc,
    IsColimit.comp_coconePointUniqueUpToIso_inv
      (pushout.isColimit (a.app Δ) (b.app Δ))
      (Types.Pushout.isColimitCocone (a.app Δ) (b.app Δ)) WalkingSpan.left]
  change pushout.inl (a.app Δ) (b.app Δ) ≫ _ = _
  simp only [pushout.inl, Category.assoc, HasColimit.isoOfNatIso_ι_inv_assoc,
    spanCompIso_inv_app_left, Category.id_comp, ι_preservesColimitIso_inv]
  try rfl

/-- The inverse pointwise pushout comparison sends the explicit right inclusion to the evaluated
right simplicial pushout inclusion. -/
theorem inr_inv {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (Δ : SimplexCategoryᵒᵖ) :
    Types.Pushout.inr (a.app Δ) (b.app Δ) ≫ (pushoutIso a b Δ).inv =
      (pushout.inr a b).app Δ := by
  simp only [pushoutIso, FunctorCategory.evaluation.pushoutIso,
    FunctorCategory.evaluation.colimitIso, Iso.trans_inv]
  erw [← Category.assoc,
    IsColimit.comp_coconePointUniqueUpToIso_inv
      (pushout.isColimit (a.app Δ) (b.app Δ))
      (Types.Pushout.isColimitCocone (a.app Δ) (b.app Δ)) WalkingSpan.right]
  change pushout.inr (a.app Δ) (b.app Δ) ≫ _ = _
  simp only [pushout.inr, Category.assoc, HasColimit.isoOfNatIso_ι_inv_assoc,
    spanCompIso_inv_app_right, Category.id_comp, ι_preservesColimitIso_inv]
  try rfl

/-- The pointwise pushout comparison sends a simplex from the left target to its explicit
type-theoretic pushout representative. -/
@[simp]
theorem hom_inl_apply {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (Δ : SimplexCategoryᵒᵖ) (v : V.obj Δ) :
    (pushoutIso a b Δ).hom ((pushout.inl a b).app Δ v) =
      Types.Pushout.inl (a.app Δ) (b.app Δ) v := by
  have h := ConcreteCategory.congr_hom (inl_inv a b Δ) v
  simpa using congrArg (fun z ↦ (pushoutIso a b Δ).hom z) h.symm

/-- The pointwise pushout comparison sends a simplex from the right target to its explicit
type-theoretic pushout representative. -/
@[simp]
theorem hom_inr_apply {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (Δ : SimplexCategoryᵒᵖ) (w : W.obj Δ) :
    (pushoutIso a b Δ).hom ((pushout.inr a b).app Δ w) =
      Types.Pushout.inr (a.app Δ) (b.app Δ) w := by
  have h := ConcreteCategory.congr_hom (inr_inv a b Δ) w
  simpa using congrArg (fun z ↦ (pushoutIso a b Δ).hom z) h.symm

end pushoutIso

end evaluation

/-- A pushout of simplicial sets is degreewise finite when both target legs are degreewise
finite. No finiteness hypothesis on the source of the span is needed. -/
@[stacks 017N "objectwise finiteness of simplicial-set pushouts"]
instance pushout.objFinite {U V W : SSet.{u}} [V.ObjFinite] [W.ObjFinite]
    (a : U ⟶ V) (b : U ⟶ W) : (pushout a b).ObjFinite := by
  constructor
  intro Δ
  letI : Fintype (V.obj Δ) := Fintype.ofFinite _
  letI : Fintype (W.obj Δ) := Fintype.ofFinite _
  have : _root_.Finite (Types.Pushout (a.app Δ) (b.app Δ)) :=
    Finite.of_surjective (Quot.mk _) (Quot.mk_surjective)
  exact Finite.of_injective (evaluation.pushoutIso a b Δ).hom
    (injective_of_mono _)

/-- A vertex of the left target gives a vertex of the simplicial-set pushout. -/
@[stacks 017N "nonemptiness of simplicial-set pushouts from the left"]
instance pushout.nonempty_of_left {U V W : SSet.{u}} [V.Nonempty]
    (a : U ⟶ V) (b : U ⟶ W) : (pushout a b).Nonempty :=
  nonempty_of_hom (pushout.inl a b)

/-- A vertex of the right target gives a vertex of the simplicial-set pushout. -/
@[stacks 017N "nonemptiness of simplicial-set pushouts from the right"]
instance pushout.nonempty_of_right {U V W : SSet.{u}} [W.Nonempty]
    (a : U ⟶ V) (b : U ⟶ W) : (pushout a b).Nonempty :=
  nonempty_of_hom (pushout.inr a b)

/-- A pushout of simplicial sets has dimension at most the maximum of dimension bounds for its
two target legs. -/
@[stacks 017N "dimension bound for simplicial-set pushouts"]
theorem pushout.hasDimensionLE {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (dV dW : ℕ) [V.HasDimensionLE dV] [W.HasDimensionLE dW] :
    (pushout a b).HasDimensionLE (max dV dW) := by
  constructor
  intro n hn
  ext z
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  have h : ∀ q : Types.Pushout (a.app (Opposite.op ⦋n⦌))
      (b.app (Opposite.op ⦋n⦌)),
      (evaluation.pushoutIso a b (Opposite.op ⦋n⦌)).inv q ∈
        (pushout a b).degenerate n := by
    rintro ⟨v | w⟩
    · rw [show (evaluation.pushoutIso a b (Opposite.op ⦋n⦌)).inv
          (Quot.mk _ (Sum.inl v)) = (pushout.inl a b).app _ v from
        ConcreteCategory.congr_hom (evaluation.pushoutIso.inl_inv a b _) v]
      apply degenerate_app_apply _ (pushout.inl a b)
      rw [V.degenerate_eq_univ_of_hasDimensionLT (dV + 1) n
        ((Nat.succ_le_succ (Nat.le_max_left _ _)).trans hn)]
      trivial
    · rw [show (evaluation.pushoutIso a b (Opposite.op ⦋n⦌)).inv
          (Quot.mk _ (Sum.inr w)) = (pushout.inr a b).app _ w from
        ConcreteCategory.congr_hom (evaluation.pushoutIso.inr_inv a b _) w]
      apply degenerate_app_apply _ (pushout.inr a b)
      rw [W.degenerate_eq_univ_of_hasDimensionLT (dW + 1) n
        ((Nat.succ_le_succ (Nat.le_max_right _ _)).trans hn)]
      trivial
  simpa using h ((evaluation.pushoutIso a b (Opposite.op ⦋n⦌)).hom z)

/-- Eventual degeneracy is closed under pushouts of simplicial sets. -/
@[stacks 017N "eventual degeneracy of simplicial-set pushouts"]
theorem EventuallyDegenerate.pushout {U V W : SSet.{u}} (a : U ⟶ V) (b : U ⟶ W)
    (hV : V.EventuallyDegenerate) (hW : W.EventuallyDegenerate) :
    (pushout a b).EventuallyDegenerate := by
  obtain ⟨dV, hdV⟩ := hV.exists_bound
  obtain ⟨dW, hdW⟩ := hW.exists_bound
  letI := hdV
  letI := hdW
  exact ⟨⟨max dV dW, pushout.hasDimensionLE a b dV dW⟩⟩

/-- Eventual degeneracy is inferred for simplicial-set pushouts from the two target legs. -/
@[stacks 017N "eventual-degeneracy instance for simplicial-set pushouts"]
instance pushout.eventuallyDegenerate {U V W : SSet.{u}}
    [V.EventuallyDegenerate] [W.EventuallyDegenerate]
    (a : U ⟶ V) (b : U ⟶ W) : (pushout a b).EventuallyDegenerate :=
  EventuallyDegenerate.pushout a b inferInstance inferInstance

end SSet
