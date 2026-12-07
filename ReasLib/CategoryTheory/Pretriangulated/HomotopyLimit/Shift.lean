module

public import ReasLib.CategoryTheory.InverseSystem.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Comparison
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite Tails of Sequential Homotopy Limits

@stack 08TC

Deleting a finite prefix from a sequential inverse system does not change its
homotopy limit. Comparison data is restricted through the canonical shift of
its source cone, so naturality and all prefix equations remain part of the
cone rather than separate hypotheses.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.SequentialInverseSystem

variable {D : Type u} [Category.{v} D]

/-- Reindex a family of maps to the stages of an inverse system along its finite tail. The map
at shifted stage `i` is the original map at stage `n + i`. -/
@[stacks 08TC]
abbrev shiftStageMap (K : SequentialInverseSystem D) {X : D}
    (stageMap : ∀ i : ℕ, X ⟶ K.obj (op i)) (n : ℕ) :
    ∀ i : ℕ, X ⟶ (K.shift n).obj (op i) :=
  fun i ↦ stageMap (n + i)

/-- Evaluation of a shifted family of stage maps is evaluation of the original family at the
corresponding tail index. -/
@[simp, stacks 08TC]
theorem shiftStageMap_apply (K : SequentialInverseSystem D) {X : D}
    (stageMap : ∀ i : ℕ, X ⟶ K.obj (op i)) (n i : ℕ) :
    K.shiftStageMap stageMap n i = stageMap (n + i) := rfl

end CategoryTheory.SequentialInverseSystem

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace IsOf

/-- Stacks 08TC: deleting a finite prefix of a sequential inverse system does not change whether
a fixed object is its homotopy limit. -/
@[stacks 08TC]
theorem shift_iff (K : SequentialInverseSystem D) (X : D) (n : ℕ) :
    HomotopyLimit.IsOf K X ↔ HomotopyLimit.IsOf (K.shift n) X := sorry

/-- A homotopy-limit witness for a sequential inverse system gives one for every finite tail. -/
@[stacks 08TC]
theorem shift {K : SequentialInverseSystem D} {X : D}
    (h : HomotopyLimit.IsOf K X) (n : ℕ) :
    HomotopyLimit.IsOf (K.shift n) X := (shift_iff K X n).mp h

/-- A homotopy-limit witness for a finite tail extends across the deleted prefix. -/
@[stacks 08TC]
theorem of_shift {K : SequentialInverseSystem D} {X : D} {n : ℕ}
    (h : HomotopyLimit.IsOf (K.shift n) X) : HomotopyLimit.IsOf K X :=
  (shift_iff K X n).mpr h

end IsOf

namespace Presentation

open SequentialInverseSystem.Milnor

section ProductMaps

omit [Limits.HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The map of explicit products which forgets the first `n` coordinates. -/
def tailRestriction {K : SequentialInverseSystem D}
    (P : LimitCone (Discrete.functor K.family)) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) :
    P.cone.pt ⟶ Q.cone.pt :=
  Q.isLimit.lift (Fan.mk P.cone.pt fun i ↦ ProductCone.projection P (n + i))

@[reassoc (attr := simp)]
theorem tailRestriction_projection {K : SequentialInverseSystem D}
    (P : LimitCone (Discrete.functor K.family)) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) (i : ℕ) :
    tailRestriction P n Q ≫ ProductCone.projection Q i =
      ProductCone.projection P (n + i) :=
  Q.isLimit.fac _ ⟨i⟩

/-- The reverse product map uses the actual transition from `n + i` to `i`.
It is a homotopy inverse for Milnor differences, rather than an inverse of
`tailRestriction` on the products themselves. -/
def tailTransition {K : SequentialInverseSystem D}
    (P : LimitCone (Discrete.functor K.family)) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) :
    Q.cone.pt ⟶ P.cone.pt :=
  P.isLimit.lift (Fan.mk Q.cone.pt fun i ↦
    ProductCone.projection Q i ≫ K.transitionMap (Nat.le_add_left i n))

@[reassoc (attr := simp)]
theorem tailTransition_projection {K : SequentialInverseSystem D}
    (P : LimitCone (Discrete.functor K.family)) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) (i : ℕ) :
    tailTransition P n Q ≫ ProductCone.projection P i =
      ProductCone.projection Q i ≫ K.transitionMap (Nat.le_add_left i n) :=
  P.isLimit.fac _ ⟨i⟩

end ProductMaps

/-- Removing the finite contractible prefix of a Milnor triangle, with the
inclusion and connecting map specified by the two explicit product maps. -/
theorem shift_distinguished {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) :
    Triangle.mk (P.ι ≫ tailRestriction P.product n Q)
      (ProductCone.difference (K.shift n) Q)
      (tailTransition P.product n Q ≫ P.connecting) ∈ distTriang D := sorry

/-- Restore a finite prefix of a Milnor triangle using its actual transition
maps. No presentation, connecting map, or inverse is selected from existence. -/
theorem ofShift_distinguished {K : SequentialInverseSystem D} {X : D} {n : ℕ}
    (P : Presentation (K.shift n) X)
    (Q : LimitCone (Discrete.functor K.family)) :
    Triangle.mk (P.ι ≫ tailTransition Q n P.product)
      (ProductCone.difference K Q)
      (tailRestriction Q n P.product ≫ P.connecting) ∈ distTriang D := sorry

/-- Restrict a specified presentation to a finite tail, retaining its apex.
The target product is supplied explicitly. -/
def shift {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) :
    Presentation (K.shift n) X where
  product := Q
  ι := P.ι ≫ tailRestriction P.product n Q
  connecting := tailTransition P.product n Q ≫ P.connecting
  distinguished := shift_distinguished P n Q

@[simp, reassoc]
theorem shift_stageProjection {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) (i : ℕ) :
    (P.shift n Q).stageProjection i = P.stageProjection (n + i) := by
  change (P.ι ≫ tailRestriction P.product n Q) ≫ ProductCone.projection Q i = _
  rw [Category.assoc, tailRestriction_projection]
  rfl

/-- Extend a specified tail presentation across a finite prefix. -/
def ofShift {K : SequentialInverseSystem D} {X : D} {n : ℕ}
    (P : Presentation (K.shift n) X)
    (Q : LimitCone (Discrete.functor K.family)) : Presentation K X where
  product := Q
  ι := P.ι ≫ tailTransition Q n P.product
  connecting := tailRestriction Q n P.product ≫ P.connecting
  distinguished := ofShift_distinguished P Q

@[simp, reassoc]
theorem ofShift_stageProjection {K : SequentialInverseSystem D} {X : D} {n : ℕ}
    (P : Presentation (K.shift n) X)
    (Q : LimitCone (Discrete.functor K.family)) (i : ℕ) :
    (P.ofShift Q).stageProjection i =
      P.stageProjection i ≫ K.transitionMap (Nat.le_add_left i n) := by
  change (P.ι ≫ tailTransition Q n P.product) ≫ ProductCone.projection Q i = _
  rw [Category.assoc, tailTransition_projection, ← Category.assoc]
  rfl

/-- Restricting the restored presentation recovers every specified tail leg. -/
@[simp]
theorem ofShift_stageProjection_tail {K : SequentialInverseSystem D} {X : D} {n : ℕ}
    (P : Presentation (K.shift n) X)
    (Q : LimitCone (Discrete.functor K.family)) (i : ℕ) :
    (P.ofShift Q).stageProjection (n + i) = P.stageProjection i := by
  rw [ofShift_stageProjection]
  exact P.stageProjection_comp_transitionMap (Nat.le_add_left i n)

end Presentation

namespace Comparison

set_option backward.isDefEq.respectTransparency false in
/-- Restrict comparison data using a supplied product of the tail stages. -/
def shift {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (C : Comparison s c) (n : ℕ)
    (Q : LimitCone (Discrete.functor (K.shift n).family)) :
    Comparison (s.shift n) c :=
  ofPresentation (C.presentation.shift n Q) (by
    intro i
    rw [Presentation.shift_stageProjection, C.comp_stageProjection]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Extend comparison data using the compatibility already stored in its source cone. -/
def ofShift {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} {n : ℕ} (C : Comparison (s.shift n) c)
    (Q : LimitCone (Discrete.functor K.family)) : Comparison s c :=
  ofPresentation (C.presentation.ofShift Q) (by
    intro i
    rw [Presentation.ofShift_stageProjection, ← Category.assoc, C.comp_stageProjection]
    exact s.stageMap_naturality (Nat.le_add_left i n))

/-- Stacks 08TC: comparison data restricts nonemptily to every finite tail. Its prescribed map
to shifted stage `i` is the original cone leg at stage `n + i`. -/
@[stacks 08TC]
theorem nonempty_shift {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} (h : Nonempty (Comparison s c)) (n : ℕ) :
    Nonempty (Comparison (s.shift n) c) := by
  obtain ⟨C⟩ := h
  obtain ⟨Q, _, _, _⟩ := C.isOf.shift n
  exact ⟨C.shift n Q⟩

/-- Stacks 08TC: comparison data on a finite tail extends across the deleted prefix. The source
cone already contains the transition compatibility needed for the restored prefix. -/
@[stacks 08TC]
theorem nonempty_of_shift {K : SequentialInverseSystem D} {s : Cone K} {L : D}
    {c : s.pt ⟶ L} {n : ℕ}
    (h : Nonempty (Comparison (s.shift n) c)) :
    Nonempty (Comparison s c) := by
  obtain ⟨C⟩ := h
  obtain ⟨Q, _, _, _⟩ := C.isOf.of_shift
  exact ⟨C.ofShift Q⟩

end Comparison

end CategoryTheory.HomotopyLimit
