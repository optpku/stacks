module

public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Products
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.TFAE

/-!
# Criteria for finite nonempty limits and colimits

This leaf characterizes finite nonempty limits using binary products and connected-limit shapes,
and records the dual coproduct criteria.  Explicit finite nonempty product constructions live in
`FiniteNonempty.Products`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

open CategoryTheory

variable (C : Type u) [Category.{v} C]

namespace HasFiniteNonemptyLimits

namespace BinaryProducts

/-- Binary products and finite connected limits give finite nonempty limits. -/
theorem ofFiniteConnected
    [HasBinaryProducts C] [HasFiniteConnectedLimits C] : HasFiniteNonemptyLimits C := by
  letI : HasEqualizers C :=
    HasFiniteConnectedLimits.hasLimitsOfShape (C := C) WalkingParallelPair
  refine ⟨fun J _ _ hJ => { has_limit := fun F => ?_ }⟩
  letI : Nonempty J := hJ
  letI : HasProduct F.obj := hasProduct_of_finite_of_nonempty C F.obj
  letI : Finite (Σ p : J × J, p.1 ⟶ p.2) := inferInstance
  letI : Nonempty (Σ p : J × J, p.1 ⟶ p.2) := by
    let j : J := Classical.choice hJ
    exact ⟨⟨(j, j), 𝟙 j⟩⟩
  letI : HasProduct (fun f : Σ p : J × J, p.1 ⟶ p.2 => F.obj f.1.2) :=
    hasProduct_of_finite_of_nonempty C (fun f : Σ p : J × J, p.1 ⟶ p.2 => F.obj f.1.2)
  exact hasLimit_of_equalizer_and_product F

/-- A category has finite nonempty limits if and only if it has binary products and finite
connected limits. -/
theorem iff_finiteConnected :
    HasFiniteNonemptyLimits C ↔ HasBinaryProducts C ∧ HasFiniteConnectedLimits C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofFiniteConnected C

/-- Binary products and equalizers give finite nonempty limits. -/
theorem ofEqualizers
    [HasBinaryProducts C] [HasEqualizers C] : HasFiniteNonemptyLimits C := by
  refine ⟨fun J _ _ hJ => { has_limit := fun F => ?_ }⟩
  letI : Nonempty J := hJ
  letI : HasProduct F.obj := hasProduct_of_finite_of_nonempty C F.obj
  letI : Finite (Σ p : J × J, p.1 ⟶ p.2) := inferInstance
  letI : Nonempty (Σ p : J × J, p.1 ⟶ p.2) := by
    let j : J := Classical.choice hJ
    exact ⟨⟨(j, j), 𝟙 j⟩⟩
  letI : HasProduct (fun f : Σ p : J × J, p.1 ⟶ p.2 => F.obj f.1.2) :=
    hasProduct_of_finite_of_nonempty C (fun f : Σ p : J × J, p.1 ⟶ p.2 => F.obj f.1.2)
  exact hasLimit_of_equalizer_and_product F

/-- Binary products and pullbacks give finite nonempty limits. -/
theorem ofPullbacks
    [HasBinaryProducts C] [HasPullbacks C] : HasFiniteNonemptyLimits C := by
  letI : HasEqualizers C := hasEqualizers_of_hasPullbacks_and_binary_products
  exact ofEqualizers C

/-- A category has finite nonempty limits if and only if it has binary products and
equalizers. -/
@[stacks 04AU "finite nonempty limits versus binary products and equalizers"]
theorem iff_equalizers :
    HasFiniteNonemptyLimits C ↔ HasBinaryProducts C ∧ HasEqualizers C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofEqualizers C

/-- A category has finite nonempty limits if and only if it has binary products and
pullbacks. -/
@[stacks 04AU "finite nonempty limits versus binary products and pullbacks"]
theorem iff_pullbacks :
    HasFiniteNonemptyLimits C ↔ HasBinaryProducts C ∧ HasPullbacks C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofPullbacks C

end BinaryProducts

/-- Finite nonempty limits, binary products with equalizers, and binary products with pullbacks
are equivalent conditions. -/
@[stacks 04AU "finite nonempty limit criteria"]
theorem tfae :
  [HasFiniteNonemptyLimits C, HasBinaryProducts C ∧ HasEqualizers C,
      HasBinaryProducts C ∧ HasPullbacks C].TFAE := by
  tfae_have 1 ↔ 2 := HasFiniteNonemptyLimits.BinaryProducts.iff_equalizers C
  tfae_have 1 ↔ 3 := HasFiniteNonemptyLimits.BinaryProducts.iff_pullbacks C
  tfae_finish

end HasFiniteNonemptyLimits

namespace HasFiniteNonemptyColimits

namespace BinaryCoproducts

/-- Binary coproducts and finite connected colimits give finite nonempty colimits. -/
theorem ofFiniteConnected
    [HasBinaryCoproducts C] [HasFiniteConnectedColimits C] :
    HasFiniteNonemptyColimits C := by
  letI : HasCoequalizers C :=
    HasFiniteConnectedColimits.hasColimitsOfShape (C := C) WalkingParallelPair
  letI : HasBinaryProducts Cᵒᵖ := inferInstance
  letI : HasEqualizers Cᵒᵖ := inferInstance
  letI : HasFiniteNonemptyLimits Cᵒᵖ :=
    HasFiniteNonemptyLimits.BinaryProducts.ofEqualizers Cᵒᵖ
  exact HasFiniteNonemptyLimits.unop C

/-- A category has finite nonempty colimits if and only if it has binary coproducts and finite
connected colimits. -/
theorem iff_finiteConnected :
    HasFiniteNonemptyColimits C ↔
      HasBinaryCoproducts C ∧ HasFiniteConnectedColimits C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofFiniteConnected C

/-- Binary coproducts and coequalizers construct all finite nonempty colimits. -/
theorem ofCoequalizers
    [HasBinaryCoproducts C] [HasCoequalizers C] :
    HasFiniteNonemptyColimits C := by
  letI : HasBinaryProducts Cᵒᵖ := inferInstance
  letI : HasEqualizers Cᵒᵖ := inferInstance
  letI : HasFiniteNonemptyLimits Cᵒᵖ :=
    HasFiniteNonemptyLimits.BinaryProducts.ofEqualizers Cᵒᵖ
  exact HasFiniteNonemptyLimits.unop C

/-- Binary coproducts and pushouts construct all finite nonempty colimits. -/
theorem ofPushouts
    [HasBinaryCoproducts C] [HasPushouts C] :
    HasFiniteNonemptyColimits C := by
  letI : HasBinaryProducts Cᵒᵖ := inferInstance
  letI : HasPullbacks Cᵒᵖ := inferInstance
  letI : HasFiniteNonemptyLimits Cᵒᵖ :=
    HasFiniteNonemptyLimits.BinaryProducts.ofPullbacks Cᵒᵖ
  exact HasFiniteNonemptyLimits.unop C

/-- A category has finite nonempty colimits if and only if it has binary coproducts and
coequalizers. -/
@[stacks 04AW "finite nonempty colimits versus binary coproducts and coequalizers"]
theorem iff_coequalizers :
    HasFiniteNonemptyColimits C ↔ HasBinaryCoproducts C ∧ HasCoequalizers C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofCoequalizers C

/-- A category has finite nonempty colimits if and only if it has binary coproducts and
pushouts. -/
@[stacks 04AW "finite nonempty colimits versus binary coproducts and pushouts"]
theorem iff_pushouts :
    HasFiniteNonemptyColimits C ↔ HasBinaryCoproducts C ∧ HasPushouts C := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact ofPushouts C

end BinaryCoproducts

/-- Finite nonempty colimits, binary coproducts with coequalizers, and binary coproducts with
pushouts are equivalent conditions. -/
@[stacks 04AW "finite nonempty colimit criteria"]
theorem tfae :
  [HasFiniteNonemptyColimits C, HasBinaryCoproducts C ∧ HasCoequalizers C,
      HasBinaryCoproducts C ∧ HasPushouts C].TFAE := by
  tfae_have 1 ↔ 2 := HasFiniteNonemptyColimits.BinaryCoproducts.iff_coequalizers C
  tfae_have 1 ↔ 3 := HasFiniteNonemptyColimits.BinaryCoproducts.iff_pushouts C
  tfae_finish

end HasFiniteNonemptyColimits

end CategoryTheory.Limits
