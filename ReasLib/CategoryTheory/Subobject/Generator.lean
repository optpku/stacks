module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import ReasLib.CategoryTheory.Generator.Subobject
public import ReasLib.Order.Set.CardinalChain
import Mathlib.Tactic.CrossRefAttribute

/-!
# Subobject bounds from a separator

The factor-set map sends a subobject of `X` to the set of morphisms from a fixed
object that factor through it. In a balanced category with pullbacks, a separator
makes this map injective, yielding a cardinality bound for subobjects. The chain
bounds only require the weaker preadditive, balanced, and kernel hypotheses below.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {G X : C}

namespace Subobject

/-- The morphisms `G ⟶ X` that factor through a subobject `S` of `X`. -/
@[stacks 0E8N "factor-set owner"]
def factorSet (S : Subobject X) (G : C) : Set (G ⟶ X) :=
  { f | S.Factors f }

/-- Membership in a factor set is factorization through the corresponding subobject. -/
@[simp]
theorem mem_factorSet (G : C) (S : Subobject X) (f : G ⟶ X) :
    f ∈ S.factorSet G ↔ S.Factors f := Iff.rfl

/-- Enlarging a subobject enlarges its factor set. -/
theorem monotone_factorSet (G : C) :
    Monotone fun S : Subobject X ↦ S.factorSet G := by
  intro P Q hPQ f hf
  exact Subobject.factors_of_le f hPQ hf

/-- In a balanced category with pullbacks, a separator distinguishes subobjects by
their factor sets. Pullbacks allow comparison through the intersection of two
subobjects, even when neither contains the other. -/
theorem factorSet_injective [Balanced C] [HasPullbacks C]
    (hG : IsSeparator G) :
    Function.Injective fun S : Subobject X ↦ S.factorSet G := by
  intro P Q h
  apply eq_of_isDetecting hG.isDetector P Q
  intro Y hY f
  obtain rfl := (ObjectProperty.singleton_iff G Y).mp hY
  exact Set.ext_iff.mp h f

namespace GeneratorBound

private theorem monotone_sets_eventuallyConstant {ι T : Type v} [LinearOrder ι]
    (h : Cardinal.mk T < Order.cof ι) (F : ι → Set T) (hF : Monotone F) :
    ∃ i : ι, ∀ j : ι, i ≤ j → F j = F i := by
  classical
  let A := {f : T // ∃ i, f ∈ F i}
  choose t ht using (fun f : A ↦ f.property)
  have hnot : ¬ IsCofinal (Set.range t) := by
    intro hcof
    exact (h.trans_le (Order.cof_le hcof)).not_ge
      (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _))
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hnot
  refine ⟨i, fun j hij ↦ Set.Subset.antisymm ?_ (hF hij)⟩
  intro f hf
  let a : A := ⟨f, j, hf⟩
  exact hF (hi (t a) (Set.mem_range_self a)).le (ht a)

variable [Preadditive C] [Balanced C] [HasKernels C]

private theorem exists_factor_not_of_lt (hG : IsSeparator G) {P Q : Subobject X}
    (hPQ : P < Q) : ∃ f : G ⟶ X, Q.Factors f ∧ ¬ P.Factors f := by
  by_contra h
  push_neg at h
  let m : (P : C) ⟶ (Q : C) := Subobject.ofLE P Q hPQ.le
  have hm : IsIso m := hG.isDetector m (by
    intro Y hY f
    obtain rfl := (ObjectProperty.singleton_iff G Y).mp hY
    have hp : P.Factors (f ≫ Q.arrow) := h _ (Subobject.factors_comp_arrow f)
    let g : G ⟶ (P : C) := P.factorThru (f ≫ Q.arrow) hp
    have hg : g ≫ m = f := by
      apply (cancel_mono Q.arrow).1
      change (g ≫ m) ≫ Q.arrow = f ≫ Q.arrow
      rw [Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply (cancel_mono m).1
    exact hg'.trans hg.symm
  )
  letI : IsIso m := hm
  have hm_arrow : m ≫ Q.arrow = P.arrow := by
    exact Subobject.ofLE_arrow hPQ.le
  have hQP : Q ≤ P := Subobject.le_of_comm (inv m) (by
    simpa only [← hm_arrow, Category.assoc, IsIso.inv_hom_id_assoc])
  exact (not_le_of_gt hPQ) hQP

/-- Lemma 19.11.1 (1): a separator rules out an increasing subobject chain indexed by a
cardinal larger than the corresponding hom-set. -/
@[stacks 0E8N "(1), increasing chains"]
theorem noStrictMonoChain (hG : IsSeparator G) (κ : Cardinal.{v})
    (hκ : Cardinal.mk (G ⟶ X) < κ) :
    ¬ ∃ S : κ.ord.ToType → Subobject X, StrictMono S := by
  rintro ⟨S, hS⟩
  have hmonoS : Monotone S := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact (hS hij).le
  have hstrict : StrictMono (fun i : κ.ord.ToType ↦ (S i).factorSet G) := by
    intro i j hij
    obtain ⟨f, hfQ, hfP⟩ := exists_factor_not_of_lt hG (hS hij)
    refine ⟨?_, ?_⟩
    · exact monotone_factorSet G (hmonoS hij.le)
    · intro hsub
      exact hfP ((mem_factorSet G (S i) f).1
        (hsub ((mem_factorSet G (S j) f).2 hfQ)))
  apply Set.CardinalChain.noStrictMono (ι := κ.ord.ToType) (T := (G ⟶ X))
    (z := (0 : G ⟶ X))
    (by simpa only [Cardinal.mk_ord_toType] using hκ)
  refine ⟨fun i : κ.ord.ToType ↦ (S i).factorSet G, hstrict, ?_⟩
  intro i
  exact (mem_factorSet G (S i) 0).2 Subobject.factors_zero

/-- Lemma 19.11.1 (2): a separator rules out a decreasing subobject chain indexed by a
cardinal larger than the corresponding hom-set. -/
@[stacks 0E8N "(2), decreasing chains"]
theorem noStrictAntiChain (hG : IsSeparator G) (κ : Cardinal.{v})
    (hκ : Cardinal.mk (G ⟶ X) < κ) :
    ¬ ∃ S : κ.ord.ToType → Subobject X, StrictAnti S := by
  rintro ⟨S, hS⟩
  have hantiS : Antitone S := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact (hS hij).le
  have hstrict : StrictAnti (fun i : κ.ord.ToType ↦ (S i).factorSet G) := by
    intro i j hij
    obtain ⟨f, hfQ, hfP⟩ := exists_factor_not_of_lt hG (hS hij)
    refine ⟨?_, ?_⟩
    · exact monotone_factorSet G (hantiS hij.le)
    · intro hsub
      exact hfP ((mem_factorSet G (S j) f).1
        (hsub ((mem_factorSet G (S i) f).2 hfQ)))
  apply Set.CardinalChain.noStrictAnti (ι := κ.ord.ToType) (T := (G ⟶ X))
    (z := (0 : G ⟶ X))
    (by simpa only [Cardinal.mk_ord_toType] using hκ)
  refine ⟨fun i : κ.ord.ToType ↦ (S i).factorSet G, hstrict, ?_⟩
  intro i
  exact (mem_factorSet G (S i) 0).2 Subobject.factors_zero

/-- Lemma 19.11.1 (3): a monotone ordinal-indexed subobject family stabilizes when the
cofinality exceeds the cardinality of the hom-set from a separator. -/
@[stacks 0E8N "(3), increasing stabilization"]
theorem monotoneEventuallyConstant (hG : IsSeparator G) (α : Ordinal.{v})
    (hα : Cardinal.mk (G ⟶ X) < α.cof)
    (S : α.ToType → Subobject X) (hS : Monotone S) :
    ∃ i : α.ToType, ∀ j : α.ToType, i ≤ j → S j = S i := by
  obtain ⟨i, hi⟩ := monotone_sets_eventuallyConstant
    (by simpa only [Ordinal.cof_toType] using hα)
    (fun i ↦ (S i).factorSet G) (fun _ _ hij ↦ monotone_factorSet G (hS hij))
  refine ⟨i, fun j hij ↦ ?_⟩
  by_contra hne
  have hlt : S i < S j := lt_iff_le_not_ge.mpr
    ⟨hS hij, fun hji ↦ hne (le_antisymm hji (hS hij))⟩
  obtain ⟨f, hfj, hfi⟩ := exists_factor_not_of_lt hG hlt
  exact hfi ((Set.ext_iff.mp (hi j hij) f).mp hfj)

/-- Lemma 19.11.1 (4): an antitone ordinal-indexed subobject family stabilizes when the
cofinality exceeds the cardinality of the hom-set from a separator. -/
@[stacks 0E8N "(4), decreasing stabilization"]
theorem antitoneEventuallyConstant (hG : IsSeparator G) (α : Ordinal.{v})
    (hα : Cardinal.mk (G ⟶ X) < α.cof)
    (S : α.ToType → Subobject X) (hS : Antitone S) :
    ∃ i : α.ToType, ∀ j : α.ToType, i ≤ j → S j = S i := by
  have hF : Monotone (fun i ↦ ((S i).factorSet G)ᶜ) := by
    intro i j hij f hf hf'
    exact hf (monotone_factorSet G (hS hij) hf')
  obtain ⟨i, hi⟩ := monotone_sets_eventuallyConstant
    (by simpa only [Ordinal.cof_toType] using hα)
    (fun i ↦ ((S i).factorSet G)ᶜ) hF
  refine ⟨i, fun j hij ↦ ?_⟩
  by_contra hne
  have hlt : S j < S i := lt_iff_le_not_ge.mpr
    ⟨hS hij, fun hij' ↦ hne (le_antisymm (hS hij) hij')⟩
  obtain ⟨f, hfi, hfj⟩ := exists_factor_not_of_lt hG hlt
  exact ((Set.ext_iff.mp (hi j hij) f).mp hfj) hfi

omit [Preadditive C] [HasKernels C] in
/-- Lemma 19.11.1 (3), generalized to balanced categories with pullbacks: the
subobjects of `X` inject into the power set of the hom-set from a separator. -/
@[stacks 0E8N "(3), subobject cardinality"]
theorem mk_le [HasPullbacks C] (hG : IsSeparator G) :
    Cardinal.mk (Subobject X) ≤ 2 ^ Cardinal.lift (Cardinal.mk (G ⟶ X)) := by
  have h := Cardinal.lift_mk_le'.2
    ⟨⟨fun S : Subobject X ↦ S.factorSet G, factorSet_injective hG⟩⟩
  rw [Cardinal.lift_id'.{v, u}, Cardinal.mk_set, Cardinal.lift_power,
    Cardinal.lift_ofNat, Cardinal.lift_umax.{v, u}] at h
  exact h

end GeneratorBound

end Subobject

end CategoryTheory
