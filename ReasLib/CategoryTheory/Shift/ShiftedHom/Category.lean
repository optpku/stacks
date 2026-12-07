module

public import ReasLib.CategoryTheory.Graded
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open scoped DirectSum

noncomputable section

universe w v u

namespace CategoryTheory

section

variable (C : Type u) [Category.{v} C]

/-- Remark 22.25.7 (09P3): if `C` has shifts by `ℤ`, then `Cᵍʳ` is the category with the same
objects as `C` and total Hom from `X` to `Y` given by `⨁ n : ℤ, ShiftedHom X Y n`. With a
compatible linear structure, these summands define the canonical grading on `Cᵍʳ`. -/
@[stacks 09P3]
structure ShiftedHomCategory where
  /-- The object of the original category underlying a shifted-Hom category object. -/
  obj : C

namespace ShiftedHomCategory

/-- The category whose morphisms are direct sums of shifted morphisms in `C`. -/
scoped notation:max C:max "ᵍʳ" => ShiftedHomCategory C

/-- A shifted-Hom category object coerces to its underlying object. -/
instance instCoe : CoeTC (Cᵍʳ) C where
  coe X := X.obj

/-- Regard an object of `C` as an object of its shifted-Hom category. -/
def of (X : C) : Cᵍʳ :=
  ⟨X⟩

/-- Coercing a shifted-Hom category object built from `X` returns `X`. -/
@[simp] theorem coe_mk (X : C) : ((⟨X⟩ : Cᵍʳ) : C) = X := rfl

/-- Coercing `of C X` to `C` returns `X`. -/
@[simp] theorem coe_of (X : C) : (of C X : C) = X := rfl

section Basic

open scoped ShiftedHomCategory

variable [Preadditive C] [HasShift C ℤ]

/-- The homogeneous degree-`n` morphisms in `Cᵍʳ`. -/
abbrev shiftedHom (X Y : Cᵍʳ) (n : ℤ) : Type v :=
  ShiftedHom (X : C) (Y : C) n

/-- The total Hom in `Cᵍʳ` is the direct sum of the shifted-Hom groups. -/
@[stacks 09P3]
abbrev homSpace (X Y : Cᵍʳ) :=
  ⨁ n : ℤ, ShiftedHom (X : C) (Y : C) n

/-- `homSpace` is definitionally the direct sum of the shifted-Hom groups. -/
theorem homSpace_def (X Y : Cᵍʳ) :
    homSpace C X Y = ⨁ n : ℤ, ShiftedHom (X : C) (Y : C) n := rfl

/-- The degree-zero identity in `Cᵍʳ`, viewed as a shifted morphism. -/
def idHom (X : Cᵍʳ) : ShiftedHom (X : C) (X : C) (0 : ℤ) :=
  ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (X : C))

/-- The identity morphism in `Cᵍʳ`, concentrated in degree zero. -/
def idSpace (X : Cᵍʳ) : homSpace C X X :=
  DirectSum.of (fun n ↦ shiftedHom C X X n) 0 (idHom C X)

/-- Composition of degree-`n` and degree-`m` shifted morphisms, in degree `n + m`. -/
@[stacks 09P3]
abbrev compHomDegree {X Y Z : Cᵍʳ} {m n : ℤ}
    (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    ShiftedHom (X : C) (Z : C) (n + m) :=
  ShiftedHom.comp f g (add_comm m n)

/-- `compHomDegree` is the `n + m` specialization of `ShiftedHom.comp`. -/
theorem compHomDegree_def {X Y Z : Cᵍʳ} {m n : ℤ}
    (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    compHomDegree C g f = ShiftedHom.comp f g (add_comm m n) := rfl

/-- Homogeneous composition is additive in its left input. -/
@[simp] theorem compHomDegree_add_left
    [h_shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
    {X Y Z : Cᵍʳ} {m n : ℤ}
    (g₁ g₂ : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    compHomDegree C (g₁ + g₂) f = compHomDegree C g₁ f + compHomDegree C g₂ f := by
  exact ShiftedHom.comp_add f g₁ g₂ (add_comm m n)

/-- Homogeneous composition is additive in its right input. -/
@[simp] theorem compHomDegree_add_right {X Y Z : Cᵍʳ} {m n : ℤ}
    (g : ShiftedHom (Y : C) (Z : C) m) (f₁ f₂ : ShiftedHom (X : C) (Y : C) n) :
    compHomDegree C g (f₁ + f₂) = compHomDegree C g f₁ + compHomDegree C g f₂ := by
  exact ShiftedHom.add_comp f₁ f₂ g (add_comm m n)

/-- Homogeneous composition commutes with integer scalars in its left input. -/
@[simp] theorem compHomDegree_smul_left
    [h_shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
    {X Y Z : Cᵍʳ} {m n : ℤ}
    (r : ℤ) (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    compHomDegree C (r • g) f = r • compHomDegree C g f := by
  exact ShiftedHom.comp_smul r f g (add_comm m n)

/-- Homogeneous composition commutes with integer scalars in its right input. -/
@[simp] theorem compHomDegree_smul_right {X Y Z : Cᵍʳ} {m n : ℤ}
    (r : ℤ) (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    compHomDegree C g (r • f) = r • compHomDegree C g f := by
  exact ShiftedHom.smul_comp r f g (add_comm m n)

/-- Composition by a fixed homogeneous morphism as an integer-linear map. -/
def compHomLinear {X Y Z : Cᵍʳ} {m n : ℤ} (g : shiftedHom C X Y m) :
    shiftedHom C Z X n →ₗ[ℤ] shiftedHom C Z Y (n + m) where
  toFun := compHomDegree C g
  map_add' := by
    intro f₁ f₂
    exact compHomDegree_add_right C g f₁ f₂
  map_smul' := by
    intro r f
    exact compHomDegree_smul_right C r g f

/-- Postcomposition by a homogeneous morphism on the total shifted-Hom space. -/
def postcomposeHom {X Y Z : Cᵍʳ} {m : ℤ} (g : shiftedHom C Y Z m) :
    homSpace C X Y →ₗ[ℤ] homSpace C X Z :=
  DirectSum.toModule ℤ ℤ (homSpace C X Z)
    (fun n ↦ (DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C X Z i) (n + m)).comp
      (compHomLinear C g))

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition, linear in a fixed homogeneous degree. -/
def composeByDegree [h_shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
    {X Y Z : Cᵍʳ} (m : ℤ) :
    shiftedHom C Y Z m →ₗ[ℤ] homSpace C X Y →ₗ[ℤ] homSpace C X Z where
  toFun := postcomposeHom C
  map_add' := by
    intro g h
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro f
    change postcomposeHom C (g + h) (DirectSum.lof ℤ ℤ _ n f) =
      postcomposeHom C g (DirectSum.lof ℤ ℤ _ n f) +
        postcomposeHom C h (DirectSum.lof ℤ ℤ _ n f)
    unfold postcomposeHom
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
    change DirectSum.lof ℤ ℤ _ (n + m) (compHomDegree C (g + h) f) =
      DirectSum.lof ℤ ℤ _ (n + m) (compHomDegree C g f) +
        DirectSum.lof ℤ ℤ _ (n + m) (compHomDegree C h f)
    rw [compHomDegree_add_left, map_add]
  map_smul' := by
    intro r g
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro f
    change postcomposeHom C (r • g) (DirectSum.lof ℤ ℤ _ n f) =
      r • postcomposeHom C g (DirectSum.lof ℤ ℤ _ n f)
    unfold postcomposeHom
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    change DirectSum.lof ℤ ℤ _ (n + m) (compHomDegree C (r • g) f) =
      r • DirectSum.lof ℤ ℤ _ (n + m) (compHomDegree C g f)
    rw [compHomDegree_smul_left, map_smul]

section Composition

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Composition on total shifted-Hom spaces as a curried bilinear map. -/
def compLinear {X Y Z : Cᵍʳ} :
    homSpace C Y Z →ₗ[ℤ] homSpace C X Y →ₗ[ℤ] homSpace C X Z :=
  DirectSum.toModule ℤ ℤ (homSpace C X Y →ₗ[ℤ] homSpace C X Z) (composeByDegree C)

/-- Composition in `Cᵍʳ`, induced by homogeneous shifted-Hom composition. -/
def compSpace {X Y Z : Cᵍʳ} (g : homSpace C Y Z) (f : homSpace C X Y) :
    homSpace C X Z :=
  compLinear C g f

/-- Composition on `DirectSum.lof` generators is homogeneous composition. -/
@[simp] theorem compSpace_lof_lof {X Y Z : Cᵍʳ} {m n : ℤ}
    (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    compSpace C
        ((DirectSum.lof ℤ ℤ (fun i ↦ ShiftedHom (Y : C) (Z : C) i) m) g)
        ((DirectSum.lof ℤ ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n) f) =
      (DirectSum.lof ℤ ℤ (fun i ↦ ShiftedHom (X : C) (Z : C) i) (n + m))
        (compHomDegree C g f) := by
  change (DirectSum.toModule ℤ ℤ
    (homSpace C X Y →ₗ[ℤ] homSpace C X Z) _) _ _ = _
  rw [DirectSum.toModule_lof]
  change (DirectSum.toModule ℤ ℤ (homSpace C X Z) _) _ = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Zero is a left zero for composition on total shifted-Hom spaces. -/
@[simp] theorem compSpace_zero_left {X Y Z : Cᵍʳ} (f : homSpace C X Y) :
    compSpace C (0 : homSpace C Y Z) f = 0 := by
  simp [compSpace, compLinear]

/-- Zero is a right zero for composition on total shifted-Hom spaces. -/
@[simp] theorem compSpace_zero_right {X Y Z : Cᵍʳ} (g : homSpace C Y Z) :
    compSpace C g (0 : homSpace C X Y) = 0 := by
  simp [compSpace, compLinear]

/-- Composition on total shifted-Hom spaces is additive in its left input. -/
@[simp] theorem compSpace_add_left {X Y Z : Cᵍʳ}
    (g₁ g₂ : homSpace C Y Z) (f : homSpace C X Y) :
    compSpace C (g₁ + g₂) f = compSpace C g₁ f + compSpace C g₂ f := by
  simp [compSpace, compLinear]

/-- Composition on total shifted-Hom spaces is additive in its right input. -/
@[simp] theorem compSpace_add_right {X Y Z : Cᵍʳ}
    (g : homSpace C Y Z) (f₁ f₂ : homSpace C X Y) :
    compSpace C g (f₁ + f₂) = compSpace C g f₁ + compSpace C g f₂ := by
  simp [compSpace, compLinear]

/-- Composition on total shifted-Hom spaces commutes with integer scalars on the left. -/
@[simp] theorem compSpace_smul_left {X Y Z : Cᵍʳ}
    (r : ℤ) (g : homSpace C Y Z) (f : homSpace C X Y) :
    compSpace C (r • g) f = r • compSpace C g f := by
  simp [compSpace, compLinear]

/-- Composition on total shifted-Hom spaces commutes with integer scalars on the right. -/
@[simp] theorem compSpace_smul_right {X Y Z : Cᵍʳ}
    (r : ℤ) (g : homSpace C Y Z) (f : homSpace C X Y) :
    compSpace C g (r • f) = r • compSpace C g f := by
  simp [compSpace, compLinear]

set_option backward.isDefEq.respectTransparency false in
/-- The category structure on `Cᵍʳ` induced by homogeneous shifted-Hom composition. -/
@[stacks 09P3 "category structure on shifted-Hom categories"]
instance instCategory : Category (Cᵍʳ) where
  Hom X Y := homSpace C X Y
  id := idSpace C
  comp f g := compSpace C g f
  id_comp := by
    intro X Y f
    change compSpace C f (idSpace C X) = f
    induction f using DirectSum.induction_on with
    | zero => simp
    | of n f =>
      change compSpace C (DirectSum.lof ℤ ℤ _ n f)
        (DirectSum.lof ℤ ℤ _ 0 (idHom C X)) = DirectSum.lof ℤ ℤ _ n f
      rw [compSpace_lof_lof]
      suffices ∀ (k : ℤ) (_ : k = n) (p : n + 0 = k),
          DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C X Y i) k
            (ShiftedHom.comp (idHom C X) f p) = DirectSum.lof ℤ ℤ _ n f by
        exact this (0 + n) (zero_add n) (add_comm n 0)
      intro k h p
      subst k
      exact congrArg (DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C X Y i) n)
        (ShiftedHom.mk₀_id_comp (0 : ℤ) rfl f)
    | add f g hf hg => simp [hf, hg]
  comp_id := by
    intro X Y f
    change compSpace C (idSpace C Y) f = f
    induction f using DirectSum.induction_on with
    | zero => simp
    | of n f =>
      change compSpace C (DirectSum.lof ℤ ℤ _ 0 (idHom C Y))
        (DirectSum.lof ℤ ℤ _ n f) = DirectSum.lof ℤ ℤ _ n f
      rw [compSpace_lof_lof]
      suffices ∀ (k : ℤ) (_ : k = n) (p : 0 + n = k),
          DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C X Y i) k
            (ShiftedHom.comp f (idHom C Y) p) = DirectSum.lof ℤ ℤ _ n f by
        exact this (n + 0) (add_zero n) (add_comm 0 n)
      intro k h p
      subst k
      exact congrArg (DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C X Y i) n)
        (ShiftedHom.comp_mk₀_id f (0 : ℤ) rfl)
    | add f g hf hg => simp [hf, hg]
  assoc := by
    intro W X Y Z f g h
    change compSpace C h (compSpace C g f) = compSpace C (compSpace C h g) f
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | of n f =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | add g g' hg hg' => simp [hg, hg']
      | of m g =>
        induction h using DirectSum.induction_on with
        | zero => simp
        | add h h' hh hh' => simp [hh, hh']
        | of l h =>
          change compSpace C (DirectSum.lof ℤ ℤ _ l h)
            (compSpace C (DirectSum.lof ℤ ℤ _ m g) (DirectSum.lof ℤ ℤ _ n f)) =
              compSpace C (compSpace C (DirectSum.lof ℤ ℤ _ l h)
                (DirectSum.lof ℤ ℤ _ m g)) (DirectSum.lof ℤ ℤ _ n f)
          rw [compSpace_lof_lof, compSpace_lof_lof, compSpace_lof_lof,
            compSpace_lof_lof]
          suffices ∀ (k : ℤ) (_ : k = n + (m + l)) (p : l + (n + m) = k),
              DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C W Z i) k
                (ShiftedHom.comp (compHomDegree C g f) h p) =
                  DirectSum.lof ℤ ℤ _ (n + (m + l))
                    (compHomDegree C (compHomDegree C h g) f) by
            exact this ((n + m) + l) (add_assoc n m l) (add_comm l (n + m))
          intro k hk p
          subst k
          apply congrArg (DirectSum.lof ℤ ℤ (fun i ↦ shiftedHom C W Z i) (n + (m + l)))
          exact ShiftedHom.comp_assoc f g h (add_comm m n) (add_comm l m)
            (by omega)

/-- The preadditive structure on `Cᵍʳ` induced by its direct-sum Hom groups. -/
@[stacks 09P3 "preadditive structure on shifted-Hom categories"]
instance instPreadditive : Preadditive (Cᵍʳ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSpace C X Y))
  add_comp := by
    intro P Q R f f' g
    exact compSpace_add_right C g f f'
  comp_add := by
    intro P Q R f g g'
    exact compSpace_add_left C g g' f

end Composition

/-- The object `X[n]` of `Cᵍʳ`, obtained by shifting its underlying object in `C`. -/
abbrev shiftObj (X : Cᵍʳ) (n : ℤ) : Cᵍʳ :=
  of C ((X : C)⟦n⟧)

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous shift of source and target on one homogeneous piece. -/
def shiftHomLinear [h_shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
    {X Y : Cᵍʳ} (n i : ℤ) :
    shiftedHom C X Y i →ₗ[ℤ] shiftedHom C (shiftObj C X n) (shiftObj C Y n) i where
  toFun f := (shiftFunctor C n).map f ≫ (shiftFunctorComm C i n).hom.app (Y : C)
  map_add' := by
    intro f g
    rw [Functor.map_add]
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' := by
    intro r f
    rw [Functor.map_zsmul]
    exact Preadditive.zsmul_comp (C := C) _ _ _


section Shift

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Simultaneous shift on the total shifted-Hom space. -/
def shiftMap {X Y : Cᵍʳ} (n : ℤ) :
    homSpace C X Y →ₗ[ℤ] homSpace C (shiftObj C X n) (shiftObj C Y n) :=
  DirectSum.toModule ℤ ℤ (homSpace C (shiftObj C X n) (shiftObj C Y n))
    (fun i ↦ (DirectSum.lof ℤ ℤ
      (fun j ↦ shiftedHom C (shiftObj C X n) (shiftObj C Y n) j) i).comp
        (shiftHomLinear C n i))

/-- `shiftMap` sends a homogeneous generator to the corresponding shifted generator. -/
@[simp] theorem shiftMap_lof {X Y : Cᵍʳ} (n i : ℤ)
    (f : ShiftedHom (X : C) (Y : C) i) :
    shiftMap C n ((DirectSum.lof ℤ ℤ (fun j ↦ shiftedHom C X Y j) i) f) =
      (DirectSum.lof ℤ ℤ
        (fun j ↦ shiftedHom C (shiftObj C X n) (shiftObj C Y n) j) i)
        ((shiftFunctor C n).map f ≫ (shiftFunctorComm C i n).hom.app (Y : C)) := by
  change (DirectSum.toModule ℤ ℤ (homSpace C (shiftObj C X n) (shiftObj C Y n)) _)
      ((DirectSum.lof ℤ ℤ (fun j ↦ shiftedHom C X Y j) i) f) = _
  rw [DirectSum.toModule_lof]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inherited shift functor on `Cᵍʳ`. -/
def shift (n : ℤ) : Cᵍʳ ⥤ Cᵍʳ where
  obj X := shiftObj C X n
  map f := shiftMap C n f
  map_id := by
    intro X
    change shiftMap C n (DirectSum.lof ℤ ℤ _ 0 (idHom C X)) =
      DirectSum.lof ℤ ℤ _ 0 (idHom C (shiftObj C X n))
    rw [shiftMap_lof]
    apply congrArg (DirectSum.lof ℤ ℤ
      (fun i ↦ shiftedHom C (shiftObj C X n) (shiftObj C X n) i) 0)
    rw [← shiftFunctorComm_symm C n 0]
    simpa [idHom, ShiftedHom.mk₀, shiftFunctorZero'] using
      (shiftFunctorZero_inv_app_shift (X := (X : C)) n).symm
  map_comp := sorry

/-- The underlying object of `shift C n` applied to `X`. -/
@[simp] theorem shift_obj (n : ℤ) (X : Cᵍʳ) :
    ((shift C n).obj X : C) = (X : C)⟦n⟧ := rfl

end Shift

end Basic

section Linear

open scoped ShiftedHomCategory

variable (R : Type w) [Ring R]
variable [Preadditive C] [Linear R C] [HasShift C ℤ]

set_option backward.isDefEq.respectTransparency false in
/-- The `R`-linear structure on `Cᵍʳ`, induced summandwise from shifted morphisms. -/
@[stacks 09P3 "linear structure on shifted-Hom categories"]
instance instLinear
    [h_shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
    [h_shift_linear : ∀ n : ℤ, Functor.Linear R (shiftFunctor C n)] :
    Linear R (Cᵍʳ) where
  homModule X Y := inferInstanceAs (Module R (homSpace C X Y))
  smul_comp := by
    intro X Y Z r f g
    change homSpace C X Y at f
    change homSpace C Y Z at g
    change compSpace C g (r • f) = r • compSpace C g f
    induction f using DirectSum.induction_on with
    | zero => simp
    | of n f =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | of m g =>
        change compSpace C (DirectSum.lof R ℤ _ m g)
          (r • DirectSum.lof R ℤ _ n f) = _
        dsimp only [homSpace, shiftedHom] at *
        rw [← (DirectSum.lof R ℤ _ n).map_smul]
        change compSpace C (DirectSum.lof ℤ ℤ _ m g)
          (DirectSum.lof ℤ ℤ _ n (r • f)) =
            r • compSpace C (DirectSum.lof ℤ ℤ _ m g) (DirectSum.lof ℤ ℤ _ n f)
        rw [compSpace_lof_lof, compSpace_lof_lof]
        change DirectSum.lof R ℤ _ (n + m) (ShiftedHom.comp (r • f) g _) = _
        rw [ShiftedHom.smul_comp, map_smul]
        rfl
      | add g h hg hh => simp [smul_add, hg, hh]
    | add f h hf hh => simp [smul_add, hf, hh]
  comp_smul := by
    intro X Y Z f r g
    change homSpace C X Y at f
    change homSpace C Y Z at g
    change compSpace C (r • g) f = r • compSpace C g f
    induction g using DirectSum.induction_on with
    | zero => simp
    | of m g =>
      induction f using DirectSum.induction_on with
      | zero => simp
      | of n f =>
        change compSpace C (r • DirectSum.lof R ℤ _ m g)
          (DirectSum.lof R ℤ _ n f) = _
        dsimp only [homSpace, shiftedHom] at *
        rw [← (DirectSum.lof R ℤ _ m).map_smul]
        change compSpace C (DirectSum.lof ℤ ℤ _ m (r • g))
          (DirectSum.lof ℤ ℤ _ n f) =
            r • compSpace C (DirectSum.lof ℤ ℤ _ m g) (DirectSum.lof ℤ ℤ _ n f)
        rw [compSpace_lof_lof, compSpace_lof_lof]
        change DirectSum.lof R ℤ _ (n + m) (ShiftedHom.comp f (r • g) _) = _
        rw [ShiftedHom.comp_smul, map_smul]
        rfl
      | add f h hf hh => simp [smul_add, hf, hh]
    | add g h hg hh => simp [smul_add, hg, hh]

section Grading

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
variable [shift_linear : ∀ n : ℤ, Functor.Linear R (shiftFunctor C n)]

/-- The degree-`n` submodule of the total Hom module in `Cᵍʳ`. -/
abbrev gradedHomDegree (X Y : Cᵍʳ) (n : ℤ) : Submodule R (X ⟶ Y) :=
  (DirectSum.lof R ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n).range

/-- Include a shifted morphism as an element of its homogeneous submodule. -/
def gradedHomDegreeOf (X Y : Cᵍʳ) (n : ℤ) :
    ShiftedHom (X : C) (Y : C) n →ₗ[R] gradedHomDegree C R X Y n where
  toFun f := ⟨DirectSum.lof R ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n f, ⟨f, rfl⟩⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp

/-- The `n`-th shifted-Hom module is canonically the degree-`n` homogeneous submodule. -/
def gradedHomDegreeEquiv (X Y : Cᵍʳ) (n : ℤ) :
    ShiftedHom (X : C) (Y : C) n ≃ₗ[R] gradedHomDegree C R X Y n where
  toFun := gradedHomDegreeOf C R X Y n
  invFun x := DirectSum.component R ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n x.1
  left_inv := by
    intro f
    simp [gradedHomDegreeOf]
  right_inv := by
    intro x
    rcases x.property with ⟨f, hf⟩
    apply Subtype.ext
    dsimp [gradedHomDegreeOf]
    rw [← hf, DirectSum.component.lof_self]
  map_add' := by
    intro x y
    apply Subtype.ext
    simp
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp

/-- Decompose the total shifted-Hom space into its homogeneous submodules. -/
def homSpaceDecompose (X Y : Cᵍʳ) :
    homSpace C X Y →ₗ[R] ⨁ n : ℤ, gradedHomDegree C R X Y n :=
  DirectSum.toModule R ℤ (⨁ n : ℤ, gradedHomDegree C R X Y n)
    (fun n ↦ (DirectSum.lof R ℤ (fun i ↦ gradedHomDegree C R X Y i) n).comp
      (gradedHomDegreeEquiv C R X Y n).toLinearMap)

/-- The canonical direct-sum decomposition of a total shifted-Hom space. -/
@[stacks 09P3 "direct-sum decomposition of shifted-Hom spaces"]
instance instHomSpaceDecomposition (X Y : Cᵍʳ) :
    DirectSum.Decomposition (gradedHomDegree C R X Y) :=
  DirectSum.Decomposition.ofLinearMap (gradedHomDegree C R X Y) (homSpaceDecompose C R X Y)
    (by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      intro f
      simp only [LinearMap.comp_apply, homSpaceDecompose, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
      rfl)
    (by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      intro f
      rcases f with ⟨f, ⟨g, rfl⟩⟩
      change homSpaceDecompose C R X Y
        (DirectSum.coeLinearMap _ (DirectSum.lof R ℤ _ n _)) = _
      rw [DirectSum.coeLinearMap_lof]
      change (DirectSum.toModule R ℤ (⨁ n : ℤ, gradedHomDegree C R X Y n) _) _ = _
      rw [DirectSum.toModule_lof]
      rfl)

/-- The canonical grading on `Cᵍʳ` by shifted-Hom degree. -/
@[stacks 09P3, reducible]
def gradedCategory : GradedCategory R (Cᵍʳ) ℤ where
  homDegree := gradedHomDegree C R
  homDecomposition := instHomSpaceDecomposition C R
  id_mem_homDegree_zero := by
    intro X
    exact ⟨idHom C X, rfl⟩
  comp_mem := by
    intro X Y Z i j f g hf hg
    rcases hf with ⟨f, rfl⟩
    rcases hg with ⟨g, rfl⟩
    exact ⟨compHomDegree C g f, (compSpace_lof_lof C g f).symm⟩

variable (X Y : Cᵍʳ) (n : ℤ)

/-- The degree-`n` morphisms in `Cᵍʳ` are canonically `ShiftedHom (X : C) (Y : C) n`. -/
@[stacks 09P3]
def homDegreeEquivShiftedHom :
    gradedHomDegree C R X Y n ≃ₗ[R] ShiftedHom (X : C) (Y : C) n :=
  (gradedHomDegreeEquiv C R X Y n).symm

/-- The homogeneous-piece equivalence sends a canonical generator to its shifted morphism. -/
@[simp] theorem homDegreeEquivShiftedHom_apply_lof
    (f : ShiftedHom (X : C) (Y : C) n) :
    homDegreeEquivShiftedHom C R X Y n
      ⟨DirectSum.lof R ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n f, ⟨f, rfl⟩⟩ = f := by
  exact (gradedHomDegreeEquiv C R X Y n).left_inv f

/-- The inverse homogeneous-piece equivalence is the canonical direct-sum generator. -/
@[simp] theorem homDegreeEquivShiftedHom_symm_apply
    (f : ShiftedHom (X : C) (Y : C) n) :
    (((homDegreeEquivShiftedHom C R X Y n).symm f :
        gradedHomDegree C R X Y n) : X ⟶ Y) =
      DirectSum.lof R ℤ (fun i ↦ ShiftedHom (X : C) (Y : C) i) n f := by
  rfl

/-- The degree-zero morphisms in `Cᵍʳ` recover the ordinary morphisms in `C`. -/
abbrev degreeZeroHomEquiv (X Y : Cᵍʳ) :
    gradedHomDegree C R X Y 0 ≃ₗ[R] ((X : C) ⟶ Y) :=
  (homDegreeEquivShiftedHom C R X Y 0).trans
    (Linear.homCongr R (Iso.refl (X : C)) ((shiftFunctorZero' C (0 : ℤ) rfl).app (Y : C)))

/-- Shifting the target by `n` translates homogeneous degree `i` to degree `n + i`. -/
@[stacks 09P3]
abbrev homDegreeShiftObjEquiv (X Y : Cᵍʳ) (i n : ℤ) :
    gradedHomDegree C R X (shiftObj C Y n) i ≃ₗ[R]
      gradedHomDegree C R X Y (n + i) :=
  ((homDegreeEquivShiftedHom C R X (shiftObj C Y n) i).trans
    (Linear.homCongr R (Iso.refl (X : C)) (shiftAdd (Y : C) n i).symm)).trans
    (homDegreeEquivShiftedHom C R X Y (n + i)).symm

end Grading

end Linear

end ShiftedHomCategory

end

end CategoryTheory
