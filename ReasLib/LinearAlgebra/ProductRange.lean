module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Product ranges of linear maps

This module owns the elementary linear-algebra condition that an injective map into a binary
product has product-shaped range, together with its scalar-extension form.  It is independent of
the geometric applications that first use the condition.
@stack 0F7Z
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace LinearMap

section Semiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N₁ : Type v} [AddCommMonoid N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommMonoid N₂] [Module R N₂]

/-- The base change of a pair-valued map, with the tensor product of the target product
identified with the product of the two base-changed targets. -/
abbrev baseChangePairMap (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] :
    B ⊗[R] M →ₗ[B] (B ⊗[R] N₁) × (B ⊗[R] N₂) :=
  (TensorProduct.prodRight R B B N₁ N₂).toLinearMap ∘ₗ s.baseChange B

/-- The base-changed pair map sends a pure tensor to the pair of pure tensors formed from the
two coordinate maps. -/
@[simp]
theorem baseChangePairMap_tmul (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] (b : B) (m : M) :
    s.baseChangePairMap B (b ⊗ₜ m) =
      (b ⊗ₜ ((LinearMap.fst R N₁ N₂).comp s) m,
        b ⊗ₜ ((LinearMap.snd R N₁ N₂).comp s) m) := by
  simp [baseChangePairMap]

/-- Distributing scalar extension over the binary target product identifies the base-changed pair
map with the product of the base-changed coordinate maps. -/
@[simp]
theorem baseChangePairMap_eq_prod (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] :
    s.baseChangePairMap B =
      LinearMap.prod (((LinearMap.fst R N₁ N₂).comp s).baseChange B)
        (((LinearMap.snd R N₁ N₂).comp s).baseChange B) := by
  ext b <;> simp [baseChangePairMap]

/-- The first coordinate of the base-changed pair map is the base change of the first coordinate
of the original map. -/
@[simp]
theorem fst_comp_baseChangePairMap (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] :
    (LinearMap.fst B (B ⊗[R] N₁) (B ⊗[R] N₂)).comp (s.baseChangePairMap B) =
      ((LinearMap.fst R N₁ N₂).comp s).baseChange B := by
  rw [baseChangePairMap_eq_prod, LinearMap.fst_prod]

/-- The second coordinate of the base-changed pair map is the base change of the second coordinate
of the original map. -/
@[simp]
theorem snd_comp_baseChangePairMap (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] :
    (LinearMap.snd B (B ⊗[R] N₁) (B ⊗[R] N₂)).comp (s.baseChangePairMap B) =
      ((LinearMap.snd R N₁ N₂).comp s).baseChange B := by
  rw [baseChangePairMap_eq_prod, LinearMap.snd_prod]

/-- The range of `s` is the product of the ranges of its two coordinate maps. -/
def rangeIsProduct (s : M →ₗ[R] N₁ × N₂) : Prop :=
  LinearMap.range s =
    (LinearMap.range ((LinearMap.fst R N₁ N₂).comp s)).prod
      (LinearMap.range ((LinearMap.snd R N₁ N₂).comp s))

/-- An injective pair-valued map identifies its source with a product of submodules of its two
target factors.  This presentation retains the explicitly chosen submodules when they are useful
in a construction. -/
def identifiesWithProdSubmodules (s : M →ₗ[R] N₁ × N₂) : Prop :=
  ∃ P₁ : Submodule R N₁,
    ∃ P₂ : Submodule R N₂,
      Function.Injective s ∧ LinearMap.range s = P₁.prod P₂

/-- The existential product-submodule formulation is equivalent to injectivity together with the
canonical coordinate-range formulation `rangeIsProduct`. -/
theorem identifiesWithProdSubmodules_iff_rangeIsProduct (s : M →ₗ[R] N₁ × N₂) :
    s.identifiesWithProdSubmodules ↔ Function.Injective s ∧ s.rangeIsProduct := by
  constructor
  · rintro ⟨P₁, P₂, hs, hr⟩
    refine ⟨hs, ?_⟩
    unfold rangeIsProduct
    rw [LinearMap.range_comp, LinearMap.range_comp, hr,
      Submodule.prod_map_fst, Submodule.prod_map_snd]
  · rintro ⟨hs, hr⟩
    exact ⟨_, _, hs, hr⟩

end Semiring

section Ring

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N₁ : Type v} [AddCommGroup N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommGroup N₂] [Module R N₂]

/-- If every first-coordinate value can be represented while the second coordinate vanishes,
then the range of a pair-valued map is the product of its coordinate ranges. -/
@[stacks 0F7Z "product range criterion"]
theorem rangeIsProduct_of_fst_range_eq (s : M →ₗ[R] N₁ × N₂)
    (hfst :
      LinearMap.range
          (((LinearMap.fst R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.snd R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.fst R N₁ N₂).comp s)) :
    s.rangeIsProduct := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨m, hm⟩ := hy
    have hx' : x - (s m).1 ∈
        LinearMap.range ((LinearMap.fst R N₁ N₂).comp s) :=
      sub_mem hx ⟨m, rfl⟩
    rw [← hfst] at hx'
    obtain ⟨n, hn⟩ := hx'
    refine ⟨(n : M) + m, ?_⟩
    apply Prod.ext
    · change (s ((n : M) + m)).1 = x
      change (s (n : M)).1 = x - (s m).1 at hn
      simpa only [map_add, Prod.fst_add, hn, sub_add_cancel]
    · change (s ((n : M) + m)).2 = y
      have hn₀ : (s (n : M)).2 = 0 := n.property
      change (s m).2 = y at hm
      simp only [map_add, Prod.snd_add, hn₀, zero_add, hm]

/-- A pair-valued map has product-shaped range exactly when every value of its first coordinate
can be represented by an element on which the second coordinate vanishes. -/
theorem rangeIsProduct_iff_fst_range_eq (s : M →ₗ[R] N₁ × N₂) :
    s.rangeIsProduct ↔
      LinearMap.range
          (((LinearMap.fst R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.snd R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.fst R N₁ N₂).comp s) := by
  constructor
  · intro hs
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨(m : M), rfl⟩
    · intro x hx
      have hxy : (x, 0) ∈ LinearMap.range s := by
        rw [hs]
        exact ⟨hx, (LinearMap.range ((LinearMap.snd R N₁ N₂).comp s)).zero_mem⟩
      obtain ⟨m, hm⟩ := hxy
      refine ⟨⟨m, ?_⟩, ?_⟩
      · change (s m).2 = 0
        exact congrArg Prod.snd hm
      · change (s m).1 = x
        exact congrArg Prod.fst hm
  · exact rangeIsProduct_of_fst_range_eq s

/-- If every second-coordinate value can be represented while the first coordinate vanishes,
then the range of a pair-valued map is the product of its coordinate ranges. -/
theorem rangeIsProduct_of_snd_range_eq (s : M →ₗ[R] N₁ × N₂)
    (hsnd :
      LinearMap.range
          (((LinearMap.snd R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.fst R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.snd R N₁ N₂).comp s)) :
    s.rangeIsProduct := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨m, hm⟩ := hx
    have hy' : y - (s m).2 ∈
        LinearMap.range ((LinearMap.snd R N₁ N₂).comp s) :=
      sub_mem hy ⟨m, rfl⟩
    rw [← hsnd] at hy'
    obtain ⟨n, hn⟩ := hy'
    refine ⟨m + (n : M), ?_⟩
    apply Prod.ext
    · change (s (m + (n : M))).1 = x
      have hn₀ : (s (n : M)).1 = 0 := n.property
      change (s m).1 = x at hm
      simp only [map_add, Prod.fst_add, hn₀, add_zero, hm]
    · change (s (m + (n : M))).2 = y
      change (s (n : M)).2 = y - (s m).2 at hn
      simp only [map_add, Prod.snd_add, hn, add_sub_cancel]

/-- A pair-valued map has product-shaped range exactly when every value of its second coordinate
can be represented by an element on which the first coordinate vanishes. -/
theorem rangeIsProduct_iff_snd_range_eq (s : M →ₗ[R] N₁ × N₂) :
    s.rangeIsProduct ↔
      LinearMap.range
          (((LinearMap.snd R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.fst R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.snd R N₁ N₂).comp s) := by
  constructor
  · intro hs
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨(m : M), rfl⟩
    · intro y hy
      have hxy : (0, y) ∈ LinearMap.range s := by
        rw [hs]
        exact ⟨(LinearMap.range ((LinearMap.fst R N₁ N₂).comp s)).zero_mem, hy⟩
      obtain ⟨m, hm⟩ := hxy
      refine ⟨⟨m, ?_⟩, ?_⟩
      · change (s m).1 = 0
        exact congrArg Prod.fst hm
      · change (s m).2 = y
        exact congrArg Prod.snd hm
  · exact rangeIsProduct_of_snd_range_eq s

/-- An injective pair-valued map identifies its source with a product of submodules when every
first-coordinate value has a representative on which the second coordinate vanishes. -/
theorem identifiesWithProdSubmodules_of_fst_range_eq (s : M →ₗ[R] N₁ × N₂)
    (hs : Function.Injective s)
    (hfst :
      LinearMap.range
          (((LinearMap.fst R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.snd R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.fst R N₁ N₂).comp s)) :
    s.identifiesWithProdSubmodules := by
  exact (identifiesWithProdSubmodules_iff_rangeIsProduct s).2
    ⟨hs, rangeIsProduct_of_fst_range_eq s hfst⟩

/-- An injective pair-valued map identifies its source with a product of submodules exactly when
every first-coordinate value has a representative on which the second coordinate vanishes. -/
theorem identifiesWithProdSubmodules_iff_fst_range_eq (s : M →ₗ[R] N₁ × N₂) :
    s.identifiesWithProdSubmodules ↔
      Function.Injective s ∧
        LinearMap.range
            (((LinearMap.fst R N₁ N₂).comp s).domRestrict
              (LinearMap.ker ((LinearMap.snd R N₁ N₂).comp s))) =
          LinearMap.range ((LinearMap.fst R N₁ N₂).comp s) := by
  rw [identifiesWithProdSubmodules_iff_rangeIsProduct,
    rangeIsProduct_iff_fst_range_eq]

/-- An injective pair-valued map identifies its source with a product of submodules when every
second-coordinate value has a representative on which the first coordinate vanishes. -/
theorem identifiesWithProdSubmodules_of_snd_range_eq (s : M →ₗ[R] N₁ × N₂)
    (hs : Function.Injective s)
    (hsnd :
      LinearMap.range
          (((LinearMap.snd R N₁ N₂).comp s).domRestrict
            (LinearMap.ker ((LinearMap.fst R N₁ N₂).comp s))) =
        LinearMap.range ((LinearMap.snd R N₁ N₂).comp s)) :
    s.identifiesWithProdSubmodules := by
  exact (identifiesWithProdSubmodules_iff_rangeIsProduct s).2
    ⟨hs, rangeIsProduct_of_snd_range_eq s hsnd⟩

/-- An injective pair-valued map identifies its source with a product of submodules exactly when
every second-coordinate value has a representative on which the first coordinate vanishes. -/
theorem identifiesWithProdSubmodules_iff_snd_range_eq (s : M →ₗ[R] N₁ × N₂) :
    s.identifiesWithProdSubmodules ↔
      Function.Injective s ∧
        LinearMap.range
            (((LinearMap.snd R N₁ N₂).comp s).domRestrict
              (LinearMap.ker ((LinearMap.fst R N₁ N₂).comp s))) =
          LinearMap.range ((LinearMap.snd R N₁ N₂).comp s) := by
  rw [identifiesWithProdSubmodules_iff_rangeIsProduct,
    rangeIsProduct_iff_snd_range_eq]

end Ring

section Semiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N₁ : Type v} [AddCommMonoid N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommMonoid N₂] [Module R N₂]

/-- Identifying the source and the two target factors by linear equivalences preserves the
property of identifying the source with a product of submodules. -/
theorem identifiesWithProdSubmodules_congr
    {M' N₁' N₂' : Type w}
    [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N₁'] [Module R N₁']
    [AddCommMonoid N₂'] [Module R N₂']
    (s : M →ₗ[R] N₁ × N₂) (t : M' →ₗ[R] N₁' × N₂')
    (eM : M ≃ₗ[R] M') (e₁ : N₁ ≃ₗ[R] N₁') (e₂ : N₂ ≃ₗ[R] N₂')
    (h : (LinearEquiv.prodCongr e₁ e₂).toLinearMap.comp s =
      t.comp eM.toLinearMap) :
    s.identifiesWithProdSubmodules ↔ t.identifiesWithProdSubmodules := by
  let e := LinearEquiv.prodCongr e₁ e₂
  have hf (m : M) : e (s m) = t (eM m) :=
    congrArg (fun f : M →ₗ[R] N₁' × N₂' => f m) h
  have hb : e.symm.toLinearMap.comp t = s.comp eM.symm.toLinearMap := by
    apply LinearMap.ext
    intro m
    apply e.injective
    simpa using (hf (eM.symm m)).symm
  constructor
  · rintro ⟨P₁, P₂, hs, hr⟩
    refine ⟨P₁.map e₁.toLinearMap, P₂.map e₂.toLinearMap, ?_, ?_⟩
    · intro x y hxy
      apply eM.symm.injective
      apply hs
      apply e.injective
      simpa only [hf, eM.apply_symm_apply] using hxy
    · calc
        LinearMap.range t = LinearMap.range (t.comp eM.toLinearMap) :=
          (LinearMap.range_comp_of_range_eq_top t eM.range).symm
        _ = LinearMap.range (e.toLinearMap.comp s) := congrArg LinearMap.range h.symm
        _ = (LinearMap.range s).map e.toLinearMap := LinearMap.range_comp _ _
        _ = _ := by
          rw [hr]
          exact LinearMap.prodMap_map_prod _ _ _ _
  · rintro ⟨P₁, P₂, ht, hr⟩
    refine ⟨P₁.map e₁.symm.toLinearMap, P₂.map e₂.symm.toLinearMap, ?_, ?_⟩
    · intro x y hxy
      apply eM.injective
      apply ht
      rw [← hf, ← hf, hxy]
    · calc
        LinearMap.range s = LinearMap.range (s.comp eM.symm.toLinearMap) :=
          (LinearMap.range_comp_of_range_eq_top s eM.symm.range).symm
        _ = LinearMap.range (e.symm.toLinearMap.comp t) := congrArg LinearMap.range hb.symm
        _ = (LinearMap.range t).map e.symm.toLinearMap := LinearMap.range_comp _ _
        _ = _ := by
          rw [hr]
          change (P₁.prod P₂).map (e₁.prodCongr e₂).symm.toLinearMap = _
          rw [LinearEquiv.prodCongr_symm]
          exact LinearMap.prodMap_map_prod e₁.symm.toLinearMap e₂.symm.toLinearMap P₁ P₂

/-- The base-changed pair map has product-shaped range. -/
def baseChangeRangeIsProduct (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] : Prop :=
  (baseChangePairMap s B).rangeIsProduct

/-- After base change, the pair-valued map identifies its source with a product of submodules of
the two base-changed target factors. -/
def baseChangeIdentifiesWithProdSubmodules (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] : Prop :=
  (baseChangePairMap s B).identifiesWithProdSubmodules

/-- The base-changed existential product-submodule formulation is equivalent to injectivity and
the canonical product-range condition after base change. -/
theorem baseChangeIdentifiesWithProdSubmodules_iff_rangeIsProduct
    (s : M →ₗ[R] N₁ × N₂) (B : Type w) [CommSemiring B] [Algebra R B] :
    s.baseChangeIdentifiesWithProdSubmodules B ↔
      Function.Injective (s.baseChangePairMap B) ∧ s.baseChangeRangeIsProduct B := by
  exact identifiesWithProdSubmodules_iff_rangeIsProduct (s.baseChangePairMap B)

end Semiring

end LinearMap
