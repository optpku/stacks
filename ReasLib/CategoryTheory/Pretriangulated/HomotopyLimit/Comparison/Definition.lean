module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons with Sequential Homotopy Limits

A `HomotopyLimit.Comparison` compares a cone over a sequential inverse system
with an explicit homotopy-limit presentation.  Naturality belongs to the source
cone, so downstream constructions do not need to carry a separate compatible
family of stage maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Stacks 08TC: a morphism from the point of a cone to a presented homotopy limit whose
composites with the presentation cone agree with the given cone. -/
@[stacks 08TC "comparison with a sequential homotopy limit"]
structure Comparison {K : SequentialInverseSystem D} (s : Cone K) {L : D}
    (c : s.pt ⟶ L) where
  /-- The explicit homotopy-limit presentation of the target. -/
  presentation : Presentation K L
  /-- The comparison morphism commutes with every leg of the two cones. -/
  comp_π (j : ℕᵒᵖ) :
    c ≫ presentation.cone.π.app j = s.π.app j

namespace Comparison

/-- Build comparison data from a morphism to the cone carried by an explicit target
presentation. -/
@[stacks 08TC]
def ofConeHom {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    (P : Presentation K L) (f : s ⟶ P.cone) : Comparison s f.hom where
  presentation := P
  comp_π := f.w

/-- The target presentation stored by `ofConeHom` is the supplied presentation. -/
@[simp]
theorem ofConeHom_presentation {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    (P : Presentation K L) (f : s ⟶ P.cone) :
    (ofConeHom P f).presentation = P := sorry

/-- Pointwise compatibility with the stage projections supplies the cone compatibility used by
`ofPresentation`. -/
theorem ofPresentation_comp_π {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (P : Presentation K L)
    (h : ∀ n : ℕ, c ≫ P.stageProjection n = s.π.app (op n)) (j : ℕᵒᵖ) :
    c ≫ P.cone.π.app j = s.π.app j := by
  exact h j.unop

/-- Build comparison data from an explicit target presentation and pointwise stage equations.
This is the bridge for source data initially presented as components rather than a cone
morphism. -/
@[stacks 08TC]
def ofPresentation {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (P : Presentation K L)
    (h : ∀ n : ℕ, c ≫ P.stageProjection n = s.π.app (op n)) :
    Comparison s c where
  presentation := P
  comp_π := ofPresentation_comp_π P h

/-- The target presentation stored by `ofPresentation` is the supplied presentation. -/
@[simp]
theorem ofPresentation_presentation {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (P : Presentation K L)
    (h : ∀ n : ℕ, c ≫ P.stageProjection n = s.π.app (op n)) :
    (ofPresentation P h).presentation = P := sorry

/-- A comparison is canonically a morphism from its source cone to the cone carried by its
target presentation. -/
@[stacks 08TC]
def coneHom {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (C : Comparison s c) : s ⟶ C.presentation.cone where
  hom := c
  w := C.comp_π

/-- The map on cone points of the cone morphism underlying a comparison is the comparison
morphism. -/
@[simp]
theorem coneHom_hom {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (C : Comparison s c) : C.coneHom.hom = c := sorry

/-- The comparison morphism followed by a presentation stage projection is the corresponding
leg of the source cone. -/
@[reassoc, stacks 08TC]
theorem comp_stageProjection {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (C : Comparison s c) (n : ℕ) :
    c ≫ C.presentation.stageProjection n = s.π.app (op n) := by
  exact C.comp_π (op n)

/-- Represented-Hom exactness lifts a cone to any supplied homotopy-limit
presentation, retaining every specified stage equation. -/
@[stacks 0H72]
theorem exists_comp_stageProjection {K : SequentialInverseSystem D} (s : Cone K) {L : D}
    (P : Presentation K L) :
    ∃ c : s.pt ⟶ L, ∀ n : ℕ, c ≫ P.stageProjection n = s.π.app (op n) := by
  let a : s.pt ⟶ P.product.cone.pt :=
    P.product.isLimit.lift (Fan.mk s.pt fun n ↦ s.π.app (op n))
  have ha (n : ℕ) :
      a ≫ SequentialInverseSystem.Milnor.ProductCone.projection P.product n =
        s.π.app (op n) :=
    P.product.isLimit.fac _ ⟨n⟩
  have hz : a ≫ SequentialInverseSystem.Milnor.ProductCone.difference K P.product = 0 := by
    apply P.product.isLimit.hom_ext
    rintro ⟨n⟩
    change (a ≫ SequentialInverseSystem.Milnor.ProductCone.difference K P.product) ≫
        SequentialInverseSystem.Milnor.ProductCone.projection P.product n =
      (0 : s.pt ⟶ P.product.cone.pt) ≫
        SequentialInverseSystem.Milnor.ProductCone.projection P.product n
    rw [Category.assoc, SequentialInverseSystem.Milnor.ProductCone.difference_comp_projection,
      Preadditive.comp_sub, ← Category.assoc, ha, ha, zero_comp]
    exact sub_eq_zero.mpr (s.w ((homOfLE (Nat.le_succ n)).op)).symm
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂
    (Triangle.mk P.ι (SequentialInverseSystem.Milnor.ProductCone.difference K P.product)
      P.connecting) P.distinguished a hz
  change a = c ≫ P.ι at hc
  have h (n : ℕ) : c ≫ P.stageProjection n = s.π.app (op n) := by
    change c ≫ (P.ι ≫ SequentialInverseSystem.Milnor.ProductCone.projection P.product n) =
      s.π.app (op n)
    rw [← Category.assoc, ← hc]
    exact ha n
  exact ⟨c, h⟩

/-- Every cone admits a compatible comparison with any supplied homotopy-limit
presentation. The witness retains that presentation and all its stage equations;
no comparison morphism is selected as public data. -/
@[stacks 0H72]
theorem exists_of_presentation {K : SequentialInverseSystem D} (s : Cone K) {L : D}
    (P : Presentation K L) :
    ∃ (c : s.pt ⟶ L) (C : Comparison s c),
      C.presentation = P ∧
        ∀ n : ℕ, c ≫ P.stageProjection n = s.π.app (op n) := by
  obtain ⟨c, h⟩ := exists_comp_stageProjection s P
  exact ⟨c, ofPresentation P h, rfl, h⟩

/-- A cone over a tower whose product exists admits a compatible homotopy-limit
comparison. Complete the Milnor difference to a distinguished triangle, then
apply represented-Hom exactness. Existence is eliminated only in `Prop`. -/
@[stacks 0H72]
theorem exists_of_hasProduct {K : SequentialInverseSystem D} [HasProduct K.family]
    (s : Cone K) :
    ∃ (L : D) (c : s.pt ⟶ L) (C : Comparison s c),
      ∀ n : ℕ, c ≫ C.presentation.stageProjection n = s.π.app (op n) := by
  let product := getLimitCone (Discrete.functor K.family)
  obtain ⟨L, ι, connecting, hT⟩ := distinguished_cocone_triangle₁
    (SequentialInverseSystem.Milnor.ProductCone.difference K product)
  let P : Presentation K L := ⟨product, ι, connecting, hT⟩
  obtain ⟨c, C, hC, hc⟩ := exists_of_presentation s P
  exact ⟨L, c, C, by simpa only [hC] using hc⟩

/-- The identity of a presented homotopy limit compares its presentation cone with the
presentation itself. -/
@[stacks 08TC]
def id {K : SequentialInverseSystem D} {L : D} (P : Presentation K L) :
    Comparison P.cone (𝟙 L) :=
  ofConeHom P (𝟙 P.cone)

/-- The target presentation stored by the identity comparison is the original presentation. -/
@[simp]
theorem id_presentation {K : SequentialInverseSystem D} {L : D}
    (P : Presentation K L) : (id P).presentation = P := sorry

/-- Precompose a comparison by a morphism to the point of its source cone. -/
@[stacks 08TC]
def precomp {K : SequentialInverseSystem D} {s : Cone K} {L W : D}
    {c : s.pt ⟶ L} (C : Comparison s c) (e : W ⟶ s.pt) :
    Comparison (s.extend e) (e ≫ c) :=
  ofConeHom C.presentation (s.extendHom e ≫ C.coneHom)

/-- Precomposition retains the target presentation. -/
@[simp]
theorem precomp_presentation {K : SequentialInverseSystem D} {s : Cone K} {L W : D}
    {c : s.pt ⟶ L} (C : Comparison s c) (e : W ⟶ s.pt) :
    (C.precomp e).presentation = C.presentation := sorry

/-- The target of comparison data satisfies the intrinsic homotopy-limit predicate. -/
@[stacks 08TC]
theorem isOf {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (C : Comparison s c) : HomotopyLimit.IsOf K L := by
  exact C.presentation.isOf

end Comparison

end CategoryTheory.HomotopyLimit
