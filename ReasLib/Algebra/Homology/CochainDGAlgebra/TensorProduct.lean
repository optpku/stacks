module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Tensor Products of Cochain Differential Graded Algebras

This file owns the Koszul tensor product of cochain differential graded algebras.  Its underlying
complex is the canonical total tensor complex.  On homogeneous pure tensors its multiplication is

`(a ⊗ b) * (a' ⊗ b') = (-1)^(deg b * deg a') (a * a') ⊗ (b * b')`.

The construction is functorial in both algebra variables.
-/

@[expose] public section

noncomputable section

universe u v w v₁ v₂

open CategoryTheory
open ComplexShape HomologicalComplex
open scoped TensorProduct

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Tensor

/-- The canonical total degree of a homogeneous tensor summand. -/
@[stacks 065W "total-degree bookkeeping for the DGA tensor product"]
theorem totalDegree (p q : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (p, q) = p + q := rfl

/-- The degree-zero tensor summand has total degree zero. -/
@[stacks 065W "degree-zero tensor summand"]
theorem zeroTotalDegree :
    (up ℤ).π (up ℤ) (up ℤ) (0, 0) = 0 := rfl

/-- Multiplying summands of bidegrees `(p, q)` and `(p', q')` has the expected total degree. -/
@[stacks 065W "multiplicative total-degree bookkeeping"]
theorem mulTotalDegree (p q p' q' : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (p + p', q + q') = (p + q) + (p' + q') := by
  change (p + p') + (q + q') = (p + q) + (p' + q')
  ac_rfl

/-- The first differential summand has total degree `p + q + 1`. -/
@[stacks 065W "left differential total-degree bookkeeping"]
theorem dLeftTotalDegree (p q : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (p + 1, q) = p + q + 1 := by
  change (p + 1) + q = p + q + 1
  ac_rfl

/-- The second differential summand has total degree `p + q + 1`. -/
@[stacks 065W "right differential total-degree bookkeeping"]
theorem dRightTotalDegree (p q : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (p, q + 1) = p + q + 1 := by
  change p + (q + 1) = p + q + 1
  rw [add_assoc]

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

/-- The ground-ring tensor bifunctor on the possibly different carrier universes of two cochain
DGAs. -/
@[stacks 065W "ground-ring tensor bifunctor for the DGA tensor product"]
abbrev baseBifunctor :
    ModuleCat.{v} R ⥤ ModuleCat.{w} R ⥤ ModuleCat.{max v w} R :=
  ModuleCat.TensorProduct.functor.{u, v, w} R

/-- The ground-ring tensor product of two homogeneous terms in possibly different carrier
universes. -/
@[stacks 065W "homogeneous module tensor for the DGA tensor product"]
abbrev baseTensor (M : ModuleCat.{v₁} R) (N : ModuleCat.{v₂} R) :
    ModuleCat.{max v₁ v₂} R :=
  ModuleCat.TensorProduct.obj R M N

/-- The canonical total tensor complex underlying the tensor product DGA. -/
@[stacks 065W "total tensor complex underlying the DGA tensor product"]
abbrev complex : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  HomologicalComplex.mapBifunctor A.toCochainComplex B.toCochainComplex
    (baseBifunctor (R := R)) (up ℤ)

/-- Include one homogeneous tensor summand into a specified total degree. -/
@[stacks 065W "homogeneous summand inclusion for the DGA tensor product"]
abbrev summandInclusion (p q n : ℤ) (h : p + q = n) :
    baseTensor (R := R) (A.X p) (B.X q) ⟶ (complex A B).X n :=
  ιMapBifunctor A.toCochainComplex B.toCochainComplex (baseBifunctor (R := R))
    (up ℤ) p q n h

/-- Homogeneous DGA multiplication as a morphism out of a module tensor product. -/
@[stacks 065W "homogeneous multiplication map for the DGA tensor product"]
abbrev mulHom (C : CochainDGAlgebra.{u, v} R) (p q : ℤ) :
    baseTensor (R := R) (C.X p) (C.X q) ⟶ C.X (p + q) :=
  ModuleCat.TensorProduct.lift R (C.mul p q)

/-- The four-factor shuffle which exchanges the two middle homogeneous factors and inserts the
Koszul sign. -/
@[stacks 065W "Koszul shuffle for the DGA tensor product"]
def koszulShuffle (p q p' q' : ℤ) :
    baseTensor (R := R)
        (baseTensor (R := R) (A.X p) (B.X q))
        (baseTensor (R := R) (A.X p') (B.X q')) ⟶
      baseTensor (R := R)
        (baseTensor (R := R) (A.X p) (A.X p'))
        (baseTensor (R := R) (B.X q) (B.X q')) :=
  ModuleCat.TensorProduct.koszulShuffle R
    (A.X p) (B.X q) (A.X p') (B.X q') q p'

/-- The Koszul product on four fixed homogeneous summands. -/
@[stacks 065W "homogeneous Koszul product component"]
def mulComponent (p q p' q' : ℤ) :
    baseTensor (R := R)
        (baseTensor (R := R) (A.X p) (B.X q))
        (baseTensor (R := R) (A.X p') (B.X q')) ⟶
      (complex A B).X ((p + q) + (p' + q')) :=
  koszulShuffle A B p q p' q' ≫
    ModuleCat.TensorProduct.map R (mulHom A p p') (mulHom B q q') ≫
      summandInclusion A B (p + p') (q + q') ((p + q) + (p' + q'))
        (mulTotalDegree p q p' q')

/-- The fixed-summand product, curried as a bilinear map. -/
@[stacks 065W "curried homogeneous multiplication for the DGA tensor product"]
abbrev mulCurried (p q p' q' : ℤ) :
    (baseTensor (R := R) (A.X p) (B.X q) : Type (max v w)) →ₗ[R]
      (baseTensor (R := R) (A.X p') (B.X q') : Type (max v w)) →ₗ[R]
      (complex A B).X ((p + q) + (p' + q')) :=
  _root_.TensorProduct.curry (mulComponent A B p q p' q').hom

/-- The target objects in a right-multiplication summand agree after total-degree transport. -/
theorem rightMulTargetEq (n m p q : ℤ) (hpq : p + q = n)
    (p' q' : ℤ) (hp'q' : (up ℤ).π (up ℤ) (up ℤ) (p', q') = m) :
    (complex A B).X ((p + q) + (p' + q')) = (complex A B).X (n + m) := by
  change p' + q' = m at hp'q'
  rw [hpq, hp'q']

/-- Right multiplication by an element of one fixed tensor summand. -/
def rightMulComponent (n m p q : ℤ) (hpq : p + q = n)
    (x : baseTensor (R := R) (A.X p) (B.X q)) (p' q' : ℤ)
    (hp'q' : (up ℤ).π (up ℤ) (up ℤ) (p', q') = m) :
    baseTensor (R := R) (A.X p') (B.X q') ⟶ (complex A B).X (n + m) :=
  ModuleCat.ofHom (mulCurried A B p q p' q' x) ≫
    eqToHom (rightMulTargetEq A B n m p q hpq p' q' hp'q')

/-- The summand family defining right multiplication on a total degree. -/
abbrev rightMulFamily (n m p q : ℤ) (hpq : p + q = n)
    (x : baseTensor (R := R) (A.X p) (B.X q)) (p' q' : ℤ)
    (hp'q' : (up ℤ).π (up ℤ) (up ℤ) (p', q') = m) :
    baseTensor (R := R) (A.X p') (B.X q') ⟶ (complex A B).X (n + m) :=
  rightMulComponent A B n m p q hpq x p' q' hp'q'

/-- Right multiplication descended from all summands in the right total degree. -/
def rightMulDesc (n m p q : ℤ) (hpq : p + q = n)
    (x : baseTensor (R := R) (A.X p) (B.X q)) :
    (complex A B).X m ⟶ (complex A B).X (n + m) :=
  mapBifunctorDesc (K₁ := A.toCochainComplex) (K₂ := B.toCochainComplex)
    (F := baseBifunctor (R := R)) (c := up ℤ)
    (rightMulFamily A B n m p q hpq x)

/-- Descended right multiplication is additive in the fixed left input. -/
theorem rightMulDesc_add (n m p q : ℤ) (hpq : p + q = n)
    (x y : baseTensor (R := R) (A.X p) (B.X q)) :
    (rightMulDesc A B n m p q hpq (x + y)).hom =
      (rightMulDesc A B n m p q hpq x).hom +
        (rightMulDesc A B n m p q hpq y).hom := by
  have h : rightMulDesc A B n m p q hpq (x + y) =
      rightMulDesc A B n m p q hpq x + rightMulDesc A B n m p q hpq y := by
    apply mapBifunctor.hom_ext
    intro p' q' hp'q'
    simp [rightMulDesc, rightMulFamily, rightMulComponent,
      Preadditive.comp_add, Preadditive.add_comp] <;> rfl
  exact congrArg ModuleCat.Hom.hom h

set_option backward.isDefEq.respectTransparency false in
/-- Descended right multiplication is linear in the fixed left input. -/
theorem rightMulDesc_smul (n m p q : ℤ) (hpq : p + q = n)
    (r : R) (x : baseTensor (R := R) (A.X p) (B.X q)) :
    (rightMulDesc A B n m p q hpq (r • x)).hom =
      r • (rightMulDesc A B n m p q hpq x).hom := by
  have h : rightMulDesc A B n m p q hpq (r • x) =
      r • rightMulDesc A B n m p q hpq x := by
    apply mapBifunctor.hom_ext
    intro p' q' hp'q'
    change p' + q' = m at hp'q'
    subst n
    subst m
    simp [rightMulDesc, rightMulFamily, rightMulComponent] <;> rfl
  exact congrArg ModuleCat.Hom.hom h

/-- Right multiplication as a linear map on one left summand. -/
def rightMulOnSummand (n m p q : ℤ) (hpq : p + q = n) :
    baseTensor (R := R) (A.X p) (B.X q) ⟶ ModuleCat.of R
      (((complex A B).X m) →ₗ[R] (complex A B).X (n + m)) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ (rightMulDesc A B n m p q hpq x).hom
      map_add' := rightMulDesc_add A B n m p q hpq
      map_smul' := rightMulDesc_smul A B n m p q hpq }

/-- The summand family defining multiplication from a total left degree. -/
abbrev mulFamily (n m p q : ℤ) (hpq : p + q = n) :
    baseTensor (R := R) (A.X p) (B.X q) ⟶ ModuleCat.of R
      (((complex A B).X m) →ₗ[R] (complex A B).X (n + m)) :=
  rightMulOnSummand A B n m p q hpq

/-- Multiplication descended from every summand of the left total degree. -/
def mulDesc (n m : ℤ) :
    (complex A B).X n ⟶ ModuleCat.of R
      (((complex A B).X m) →ₗ[R] (complex A B).X (n + m)) :=
  mapBifunctorDesc (K₁ := A.toCochainComplex) (K₂ := B.toCochainComplex)
    (F := baseBifunctor (R := R)) (c := up ℤ) (mulFamily A B n m)

/-- The unit in total degree zero. -/
@[stacks 065W "unit of the total tensor complex"]
def one : (complex A B).X 0 :=
  (summandInclusion A B 0 0 0 zeroTotalDegree).hom (A.one ⊗ₜ[R] B.one)

/-- Koszul multiplication on the total tensor complex. -/
@[stacks 065W "multiplication on the total tensor complex"]
def mul (n m : ℤ) :
    (complex A B).X n →ₗ[R] (complex A B).X m →ₗ[R] (complex A B).X (n + m) :=
  (mulDesc A B n m).hom

set_option backward.isDefEq.respectTransparency false in
/-- Koszul multiplication on two included pure tensors, in specified total degrees. -/
theorem mul_summand (p q n : ℤ) (h : p + q = n)
    (p' q' m : ℤ) (h' : p' + q' = m)
    (a : A.X p) (b : B.X q) (a' : A.X p') (b' : B.X q') :
    mul A B n m
        ((summandInclusion A B p q n h).hom (a ⊗ₜ[R] b))
        ((summandInclusion A B p' q' m h').hom (a' ⊗ₜ[R] b')) =
      ((q * p').negOnePow : R) •
        ((summandInclusion A B (p + p') (q + q') (n + m)
          (by rw [← h, ← h']; exact mulTotalDegree p q p' q')).hom
          ((A.mul p p' a a') ⊗ₜ[R] (B.mul q q' b b'))) := by
  subst n
  subst m
  change ((summandInclusion A B p q (p + q) (totalDegree p q) ≫
    mulDesc A B (p + q) (p' + q')).hom (a ⊗ₜ[R] b))
      ((summandInclusion A B p' q' (p' + q')
        (totalDegree p' q')).hom (a' ⊗ₜ[R] b')) = _
  dsimp only [summandInclusion, mulDesc, rightMulDesc]
  rw [ι_mapBifunctorDesc]
  change (summandInclusion A B p' q' (p' + q') (totalDegree p' q') ≫
    rightMulDesc A B (p + q) (p' + q') p q (totalDegree p q)
      (a ⊗ₜ[R] b)).hom (a' ⊗ₜ[R] b') = _
  dsimp only [summandInclusion, mulDesc, rightMulDesc]
  rw [ι_mapBifunctorDesc]
  change (mulComponent A B p q p' q').hom
    ((a ⊗ₜ[R] b) ⊗ₜ[R] (a' ⊗ₜ[R] b')) = _
  simp [mulComponent, koszulShuffle, ModuleCat.TensorProduct.koszulShuffle,
    mulHom, ModuleCat.TensorProduct.lift, ModuleCat.TensorProduct.map]
  rw [← Int.coe_negOnePow R (q * p')]
  rcases Int.units_eq_one_or (q * p').negOnePow with h | h <;> rw [h] <;> simp

/-- Transport of an included pure tensor agrees with transport in its two factors. -/
theorem summandInclusion_cast (p q n p' q' n' : ℤ)
    (h : p + q = n) (h' : p' + q' = n')
    (hp : p = p') (hq : q = q') (hn : n = n') (x : A.X p) (y : B.X q) :
    cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w))) hn)
      ((summandInclusion A B p q n h).hom (x ⊗ₜ[R] y)) =
    (summandInclusion A B p' q' n' h').hom
      ((cast (congrArg (fun i : ℤ ↦ (A.X i : Type v)) hp) x) ⊗ₜ[R]
       (cast (congrArg (fun i : ℤ ↦ (B.X i : Type w)) hq) y)) := by
  subst p'
  subst q'
  subst n'
  rfl

/-- Linear maps on a total tensor degree are determined by homogeneous pure tensors. -/
theorem linearMap_ext {n : ℤ} {M : Type (max v w)} [AddCommGroup M] [Module R M]
    {f g : (complex A B).X n →ₗ[R] M}
    (h : ∀ (p q : ℤ) (hpq : p + q = n) (x : A.X p) (y : B.X q),
      f ((summandInclusion A B p q n hpq).hom (x ⊗ₜ[R] y)) =
        g ((summandInclusion A B p q n hpq).hom (x ⊗ₜ[R] y))) : f = g := by
  suffices he : ModuleCat.ofHom f = ModuleCat.ofHom g from congrArg ModuleCat.Hom.hom he
  apply mapBifunctor.hom_ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact h p q hpq x y

set_option backward.isDefEq.respectTransparency false in
/-- Koszul multiplication on the total tensor complex is associative. -/
@[stacks 065W "associativity of total Koszul multiplication"]
theorem mul_assoc (i j k : ℤ) (a : (complex A B).X i) (b : (complex A B).X j)
    (c : (complex A B).X k) :
    cast (congrArg (fun n : ℤ ↦ ((complex A B).X n : Type (max v w))) (add_assoc i j k))
      (mul A B (i + j) k (mul A B i j a b) c) =
        mul A B i (j + k) a (mul A B j k b c) := by
  let T := (eqToHom (congrArg (complex A B).X (add_assoc i j k))).hom
  let L := (mul A B i j).compr₂ ((mul A B (i + j) k).compr₂ T)
  let K := LinearMap.mk₂ R
    (fun a b ↦ (mul A B i (j + k) a).comp (mul A B j k b))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
  have transport {n m : ℤ} (h : n = m) (z : (complex A B).X n) :
      (eqToHom (congrArg (complex A B).X h)).hom z =
        cast (congrArg (fun l : ℤ ↦ ((complex A B).X l : Type (max v w))) h) z := by
    subst m
    rfl
  have he : L = K := by
    apply linearMap_ext A B
    intro p q hpq x y
    subst i
    apply linearMap_ext A B
    intro p' q' hp'q' x' y'
    subst j
    apply linearMap_ext A B
    intro p'' q'' hp''q'' x'' y''
    subst k
    change (eqToHom (congrArg (complex A B).X
        (add_assoc (p + q) (p' + q') (p'' + q'')))).hom
      (mul A B ((p + q) + (p' + q')) (p'' + q'')
        (mul A B (p + q) (p' + q')
          ((summandInclusion A B p q _ (totalDegree p q)).hom (x ⊗ₜ[R] y))
          ((summandInclusion A B p' q' _ (totalDegree p' q')).hom (x' ⊗ₜ[R] y')))
        ((summandInclusion A B p'' q'' _ (totalDegree p'' q'')).hom (x'' ⊗ₜ[R] y''))) =
      mul A B (p + q) ((p' + q') + (p'' + q''))
        ((summandInclusion A B p q _ (totalDegree p q)).hom (x ⊗ₜ[R] y))
        (mul A B (p' + q') (p'' + q'')
          ((summandInclusion A B p' q' _ (totalDegree p' q')).hom (x' ⊗ₜ[R] y'))
          ((summandInclusion A B p'' q'' _ (totalDegree p'' q'')).hom (x'' ⊗ₜ[R] y'')))
    rw [mul_summand, mul_summand]
    simp only [map_smul, LinearMap.smul_apply]
    rw [mul_summand, mul_summand]
    simp only [map_smul]
    rw [transport (add_assoc (p + q) (p' + q') (p'' + q'')),
      summandInclusion_cast A B
      ((p + p') + p'') ((q + q') + q'')
      (((p + q) + (p' + q')) + (p'' + q''))
      (p + (p' + p'')) (q + (q' + q''))
      ((p + q) + ((p' + q') + (p'' + q'')))
      (by omega) (by omega)
      (add_assoc p p' p'') (add_assoc q q' q'') (add_assoc _ _ _)]
    rw [A.mul_assoc, B.mul_assoc]
    simp only [smul_smul]
    congr 1
    have hs : (q * p').negOnePow * ((q + q') * p'').negOnePow =
        (q' * p'').negOnePow * (q * (p' + p'')).negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add]
      congr 1
      ring
    simpa only [Units.val_mul, Int.cast_mul] using
      congrArg (fun z : ℤˣ ↦ ((z : ℤ) : R)) hs
  have h := congrArg (fun f ↦ f a b c) he
  change (eqToHom (congrArg (complex A B).X (add_assoc i j k))).hom
    (mul A B (i + j) k (mul A B i j a b) c) = _ at h
  rw [transport (add_assoc i j k)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The pure tensor of the units is a left unit for Koszul multiplication. -/
@[stacks 065W "left unit of total Koszul multiplication"]
theorem one_mul (n : ℤ) (a : (complex A B).X n) :
    cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w))) (zero_add n))
      (mul A B 0 n (one A B) a) = a := by
  let L : (complex A B).X n ⟶ (complex A B).X n :=
    ModuleCat.ofHom (mul A B 0 n (one A B)) ≫
      eqToHom (congrArg (complex A B).X (zero_add n))
  have transport {i j : ℤ} (e : i = j) (z : (complex A B).X i) :
      (eqToHom (congrArg (complex A B).X e)).hom z =
        cast (congrArg (fun k : ℤ ↦ ((complex A B).X k : Type (max v w))) e) z := by
    subst j
    rfl
  have hL : L = 𝟙 _ := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = n at hpq
    subst n
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [L, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply]
    rw [transport (zero_add (p + q))]
    change cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w)))
      (zero_add (p + q)))
      (mul A B 0 (p + q) (one A B)
        ((summandInclusion A B p q (p + q) (totalDegree p q)).hom (x ⊗ₜ[R] y))) =
      (summandInclusion A B p q (p + q) (totalDegree p q)).hom (x ⊗ₜ[R] y)
    dsimp only [one]
    rw [mul_summand]
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    rw [summandInclusion_cast A B (0 + p) (0 + q) (0 + (p + q)) p q (p + q)
      _ (totalDegree p q) (zero_add p) (zero_add q) (zero_add (p + q))]
    rw [A.one_mul, B.one_mul]
  have h := congrArg (fun f ↦ f.hom a) hL
  dsimp only [L] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.id_apply] at h
  rw [transport (zero_add n)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The pure tensor of the units is a right unit for Koszul multiplication. -/
@[stacks 065W "right unit of total Koszul multiplication"]
theorem mul_one (n : ℤ) (a : (complex A B).X n) :
    cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w))) (add_zero n))
      (mul A B n 0 a (one A B)) = a := by
  let L : (complex A B).X n ⟶ (complex A B).X n :=
    ModuleCat.ofHom ((mul A B n 0).flip (one A B)) ≫
      eqToHom (congrArg (complex A B).X (add_zero n))
  have transport {i j : ℤ} (e : i = j) (z : (complex A B).X i) :
      (eqToHom (congrArg (complex A B).X e)).hom z =
        cast (congrArg (fun k : ℤ ↦ ((complex A B).X k : Type (max v w))) e) z := by
    subst j
    rfl
  have hL : L = 𝟙 _ := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = n at hpq
    subst n
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [L, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply]
    rw [transport (add_zero (p + q))]
    change cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w)))
      (add_zero (p + q)))
      (mul A B (p + q) 0
        ((summandInclusion A B p q (p + q) (totalDegree p q)).hom (x ⊗ₜ[R] y)) (one A B)) =
      (summandInclusion A B p q (p + q) (totalDegree p q)).hom (x ⊗ₜ[R] y)
    dsimp only [one]
    rw [mul_summand]
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    rw [summandInclusion_cast A B (p + 0) (q + 0) ((p + q) + 0) p q (p + q)
      _ (totalDegree p q) (add_zero p) (add_zero q) (add_zero (p + q))]
    rw [A.mul_one, B.mul_one]
  have h := congrArg (fun f ↦ f.hom a) hL
  dsimp only [L] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.id_apply] at h
  rw [transport (add_zero n)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The differential of an included pure tensor, before bundling the tensor DGA. -/
theorem differential_summand (p q n : ℤ) (h : p + q = n)
    (x : A.X p) (y : B.X q) :
    (complex A B).d n (n + 1)
        ((summandInclusion A B p q n h).hom (x ⊗ₜ[R] y)) =
      (summandInclusion A B (p + 1) q (n + 1) (by omega)).hom
          (A.d p x ⊗ₜ[R] y) +
        p.negOnePow •
          (summandInclusion A B p (q + 1) (n + 1) (by omega)).hom
            (x ⊗ₜ[R] B.d q y) := by
  subst n
  have hd : summandInclusion A B p q (p + q) (totalDegree p q) ≫
      (complex A B).d (p + q) (p + q + 1) =
    ModuleCat.TensorProduct.map R (A.d p) (𝟙 (B.X q)) ≫
        summandInclusion A B (p + 1) q (p + q + 1) (dLeftTotalDegree p q) +
      p.negOnePow •
        (ModuleCat.TensorProduct.map R (𝟙 (A.X p)) (B.d q) ≫
          summandInclusion A B p (q + 1) (p + q + 1) (dRightTotalDegree p q)) := by
    dsimp only [summandInclusion]
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
      mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq A.toCochainComplex B.toCochainComplex
        (baseBifunctor (R := R)) (up ℤ) (by rfl : (up ℤ).Rel p (p + 1)) q
        (p + q + 1) (dLeftTotalDegree p q),
      mapBifunctor.d₂_eq A.toCochainComplex B.toCochainComplex
        (baseBifunctor (R := R)) (up ℤ) p (by rfl : (up ℤ).Rel q (q + 1))
        (p + q + 1) (dRightTotalDegree p q)]
    simp [ComplexShape.ε₁, ComplexShape.ε₂, baseBifunctor,
      ModuleCat.TensorProduct.functor]
  simpa [ModuleCat.hom_comp, ModuleCat.TensorProduct.map] using
    congrArg (fun f ↦ f.hom (x ⊗ₜ[R] y)) hd

/-- Transporting the total degree preserves the homogeneous tensor representative. -/
theorem summandInclusion_cast_total (p q n n' : ℤ) (h : p + q = n)
    (hn : n = n') (x : A.X p) (y : B.X q) :
    cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w))) hn)
        ((summandInclusion A B p q n h).hom (x ⊗ₜ[R] y)) =
      (summandInclusion A B p q n' (h.trans hn)).hom (x ⊗ₜ[R] y) := by
  subst n'
  rfl

/-- Moving a cast in the left factor across a homogeneous inclusion. -/
theorem summandInclusion_cast_left (p q p' n : ℤ)
    (h : p' + q = n) (hp : p = p') (x : A.X p) (y : B.X q) :
    (summandInclusion A B p' q n h).hom
        (cast (congrArg (fun i : ℤ ↦ (A.X i : Type v)) hp) x ⊗ₜ[R] y) =
      (summandInclusion A B p q n (by omega)).hom (x ⊗ₜ[R] y) := by
  subst p'
  rfl

/-- Moving a cast in the right factor across a homogeneous inclusion. -/
theorem summandInclusion_cast_right (p q q' n : ℤ)
    (h : p + q' = n) (hq : q = q') (x : A.X p) (y : B.X q) :
    (summandInclusion A B p q' n h).hom
        (x ⊗ₜ[R] cast (congrArg (fun i : ℤ ↦ (B.X i : Type w)) hq) y) =
      (summandInclusion A B p q n (by omega)).hom (x ⊗ₜ[R] y) := by
  subst q'
  rfl

/-- The integral Koszul sign acts through its image in the ground ring. -/
theorem negOnePow_smul (M : Type v₁) [AddCommGroup M] [Module R M] (i : ℤ) (x : M) :
    i.negOnePow • x = (i.negOnePow : R) • x := by
  rcases Int.units_eq_one_or i.negOnePow with h | h <;> rw [h] <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Koszul multiplication satisfies the cochain Leibniz rule. -/
@[stacks 065W "Leibniz rule for total Koszul multiplication"]
theorem leibniz (n m : ℤ) (a : (complex A B).X n) (b : (complex A B).X m) :
    (complex A B).d (n + m) (n + m + 1) (mul A B n m a b) =
      cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w)))
          (CochainDGAlgebra.leftLeibnizIndex n m))
          (mul A B (n + 1) m ((complex A B).d n (n + 1) a) b) +
        n.negOnePow •
          cast (congrArg (fun i : ℤ ↦ ((complex A B).X i : Type (max v w)))
            (CochainDGAlgebra.rightLeibnizIndex n m))
            (mul A B n (m + 1) a ((complex A B).d m (m + 1) b)) := by
  have transport {i j : ℤ} (h : i = j) (z : (complex A B).X i) :
      (eqToHom (congrArg (complex A B).X h)).hom z =
        cast (congrArg (fun k : ℤ ↦ ((complex A B).X k : Type (max v w))) h) z := by
    subst j
    rfl
  let L := (mul A B n m).compr₂ ((complex A B).d (n + m) (n + m + 1)).hom
  let K := ((mul A B (n + 1) m).compl₁₂
      ((complex A B).d n (n + 1)).hom LinearMap.id).compr₂
        (eqToHom (congrArg (complex A B).X (CochainDGAlgebra.leftLeibnizIndex n m))).hom +
    (n.negOnePow : R) • (((mul A B n (m + 1)).compl₁₂ LinearMap.id
      ((complex A B).d m (m + 1)).hom).compr₂
        (eqToHom (congrArg (complex A B).X (CochainDGAlgebra.rightLeibnizIndex n m))).hom)
  have he : L = K := by
    apply linearMap_ext A B
    intro p q hpq x y
    subst n
    apply linearMap_ext A B
    intro p' q' hp'q' x' y'
    subst m
    dsimp only [L, K, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [mul_summand, map_smul, differential_summand,
      differential_summand, differential_summand]
    simp only [negOnePow_smul (R := R), map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [mul_summand, mul_summand, mul_summand, mul_summand]
    simp only [map_smul]
    rw [A.leibniz, B.leibniz]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
      negOnePow_smul (R := R), TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
    simp only [transport (CochainDGAlgebra.leftLeibnizIndex (p + q) (p' + q')),
      transport (CochainDGAlgebra.rightLeibnizIndex (p + q) (p' + q'))]
    rw [summandInclusion_cast_total A B (p + 1 + p') (q + q')
        (p + q + 1 + (p' + q')) (p + q + (p' + q') + 1) (by omega)
        (CochainDGAlgebra.leftLeibnizIndex (p + q) (p' + q')),
      summandInclusion_cast_total A B (p + p') (q + 1 + q')
        (p + q + 1 + (p' + q')) (p + q + (p' + q') + 1) (by omega)
        (CochainDGAlgebra.leftLeibnizIndex (p + q) (p' + q')),
      summandInclusion_cast_total A B (p + (p' + 1)) (q + q')
        (p + q + (p' + q' + 1)) (p + q + (p' + q') + 1) (by omega)
        (CochainDGAlgebra.rightLeibnizIndex (p + q) (p' + q')),
      summandInclusion_cast_total A B (p + p') (q + (q' + 1))
        (p + q + (p' + q' + 1)) (p + q + (p' + q') + 1) (by omega)
        (CochainDGAlgebra.rightLeibnizIndex (p + q) (p' + q'))]
    rw [summandInclusion_cast_left A B (p + 1 + p') (q + q') (p + p' + 1)
        (p + q + (p' + q') + 1) (by omega) (CochainDGAlgebra.leftLeibnizIndex p p'),
      summandInclusion_cast_left A B (p + (p' + 1)) (q + q') (p + p' + 1)
        (p + q + (p' + q') + 1) (by omega) (CochainDGAlgebra.rightLeibnizIndex p p'),
      summandInclusion_cast_right A B (p + p') (q + 1 + q') (q + q' + 1)
        (p + q + (p' + q') + 1) (by omega) (CochainDGAlgebra.leftLeibnizIndex q q'),
      summandInclusion_cast_right A B (p + p') (q + (q' + 1)) (q + q' + 1)
        (p + q + (p' + q') + 1) (by omega) (CochainDGAlgebra.rightLeibnizIndex q q')]
    simp only [smul_add, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      ← Int.negOnePow_add]
    have h₂ : (p + q + q * (p' + 1)).negOnePow = (q * p' + p).negOnePow := by
      have hi : p + q + q * (p' + 1) = (q * p' + p) + (q + q) := by ring
      rw [hi, Int.negOnePow_add (q * p' + p) (q + q), Int.negOnePow_add q q]
      rcases Int.units_eq_one_or q.negOnePow with h | h <;> simp [h]
    have h₃ : (p + (q + 1) * p').negOnePow = (q * p' + (p + p')).negOnePow := by
      congr 1
      ring
    have h₄ : (p + q + (p' + q * p')).negOnePow =
        (q * p' + (p + p' + q)).negOnePow := by
      congr 1
      ring
    rw [h₂, h₃, h₄]
    abel
  have h := congrArg (fun f ↦ f a b) he
  dsimp only [L, K, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.id_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
  rw [transport (CochainDGAlgebra.leftLeibnizIndex n m),
    transport (CochainDGAlgebra.rightLeibnizIndex n m)] at h
  simpa only [← negOnePow_smul (R := R)] using h

end Tensor

/-- Definition 22.3.4 (065W): the Koszul tensor product of cochain differential graded
algebras, with output carrier in the maximum of the two input carrier universes. -/
@[reducible, stacks 065W]
def tensorProduct (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R) :
    CochainDGAlgebra.{u, max v w} R where
  toCochainComplex := Tensor.complex A B
  one := Tensor.one A B
  mul := Tensor.mul A B
  mul_assoc := Tensor.mul_assoc A B
  one_mul := Tensor.one_mul A B
  mul_one := Tensor.mul_one A B
  leibniz := Tensor.leibniz A B

/- The reusable notation for the Koszul tensor product of cochain DGAs over `R`. -/
set_option quotPrecheck false in
scoped[TensorProduct] notation:70 A:70 " ⊗[" R:70 "] " B:71 =>
  @CochainDGAlgebra.tensorProduct R _ A B

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

/-- The tensor-product DGA has the canonical total tensor complex underneath. -/
@[stacks 065X, simp]
theorem tensorProduct_toCochainComplex :
    (A ⊗[R] B).toCochainComplex = Tensor.complex A B := rfl

/-- The degree-`n` object of the tensor-product DGA is the degree-`n` object of the total tensor
complex. -/
@[simp]
theorem tensorProduct_X (n : ℤ) :
    (A ⊗[R] B).X n = (Tensor.complex A B).X n := rfl

/-- The tensor-product DGA unit is the included pure tensor of the two units. -/
@[simp]
theorem tensorProduct_one :
    (A ⊗[R] B).one =
      (Tensor.summandInclusion A B 0 0 0 Tensor.zeroTotalDegree).hom
        (A.one ⊗ₜ[R] B.one) := rfl

/-- The bundled tensor-product multiplication is the descended Koszul multiplication. -/
@[simp]
theorem tensorProduct_mul (n m : ℤ) :
    (A ⊗[R] B).mul n m = Tensor.mul A B n m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On homogeneous pure tensors, multiplication swaps the middle factors with the Koszul sign. -/
theorem tensorProduct_mul_pure (p q p' q' : ℤ)
    (a : A.X p) (b : B.X q) (a' : A.X p') (b' : B.X q') :
    (A ⊗[R] B).mul (p + q) (p' + q')
        ((Tensor.summandInclusion A B p q (p + q)
          (Tensor.totalDegree p q)).hom (a ⊗ₜ[R] b))
        ((Tensor.summandInclusion A B p' q' (p' + q')
          (Tensor.totalDegree p' q')).hom (a' ⊗ₜ[R] b')) =
      ((q * p').negOnePow : R) •
        ((Tensor.summandInclusion A B (p + p') (q + q') ((p + q) + (p' + q'))
          (Tensor.mulTotalDegree p q p' q')).hom
          ((A.mul p p' a a') ⊗ₜ[R] (B.mul q q' b b'))) := by
  change ((Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q) ≫
    Tensor.mulDesc A B (p + q) (p' + q')).hom (a ⊗ₜ[R] b))
      ((Tensor.summandInclusion A B p' q' (p' + q')
        (Tensor.totalDegree p' q')).hom (a' ⊗ₜ[R] b')) = _
  dsimp only [Tensor.summandInclusion, Tensor.mulDesc, Tensor.rightMulDesc]
  rw [ι_mapBifunctorDesc]
  change (Tensor.summandInclusion A B p' q' (p' + q') (Tensor.totalDegree p' q') ≫
    Tensor.rightMulDesc A B (p + q) (p' + q') p q (Tensor.totalDegree p q)
      (a ⊗ₜ[R] b)).hom (a' ⊗ₜ[R] b') = _
  dsimp only [Tensor.summandInclusion, Tensor.mulDesc, Tensor.rightMulDesc]
  rw [ι_mapBifunctorDesc]
  change (Tensor.mulComponent A B p q p' q').hom
    ((a ⊗ₜ[R] b) ⊗ₜ[R] (a' ⊗ₜ[R] b')) = _
  simp [Tensor.mulComponent, Tensor.koszulShuffle, ModuleCat.TensorProduct.koszulShuffle,
    Tensor.mulHom, ModuleCat.TensorProduct.lift, ModuleCat.TensorProduct.map]
  rw [← Int.coe_negOnePow R (q * p')]
  rcases Int.units_eq_one_or (q * p').negOnePow with h | h <;> rw [h] <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The differential on a homogeneous tensor summand is the signed sum of the two factor
differentials. -/
theorem tensorProduct_d_on_summand (p q : ℤ) :
    Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q) ≫
        (A ⊗[R] B).d (p + q) =
      ModuleCat.TensorProduct.map R (A.d p) (𝟙 (B.X q)) ≫
          Tensor.summandInclusion A B (p + 1) q (p + q + 1)
            (Tensor.dLeftTotalDegree p q) +
        p.negOnePow •
          (ModuleCat.TensorProduct.map R (𝟙 (A.X p)) (B.d q) ≫
            Tensor.summandInclusion A B p (q + 1) (p + q + 1)
              (Tensor.dRightTotalDegree p q)) := by
  change Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q) ≫
    (Tensor.complex A B).d (p + q) (p + q + 1) = _
  dsimp only [Tensor.summandInclusion]
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq A.toCochainComplex B.toCochainComplex
      (Tensor.baseBifunctor (R := R)) (up ℤ) (by rfl : (up ℤ).Rel p (p + 1)) q (p + q + 1)
      (Tensor.dLeftTotalDegree p q),
    mapBifunctor.d₂_eq A.toCochainComplex B.toCochainComplex
      (Tensor.baseBifunctor (R := R)) (up ℤ) p (by rfl : (up ℤ).Rel q (q + 1)) (p + q + 1)
      (Tensor.dRightTotalDegree p q)]
  simp [ComplexShape.ε₁, ComplexShape.ε₂, Tensor.baseBifunctor,
    ModuleCat.TensorProduct.functor]

namespace Tensor

/-- The tensor differential on a summand with a specified total degree. -/
theorem d_summand (p q n : ℤ) (h : p + q = n) :
    summandInclusion A B p q n h ≫ (A ⊗[R] B).d n =
      ModuleCat.TensorProduct.map R (A.d p) (𝟙 (B.X q)) ≫
          summandInclusion A B (p + 1) q (n + 1) (by omega) +
        p.negOnePow •
          (ModuleCat.TensorProduct.map R (𝟙 (A.X p)) (B.d q) ≫
            summandInclusion A B p (q + 1) (n + 1) (by omega)) := by
  subst n
  exact tensorProduct_d_on_summand A B p q

set_option backward.isDefEq.respectTransparency false in
/-- The unit is closed, as required for the two tensor-factor homomorphisms. -/
theorem unit_closed (C : CochainDGAlgebra.{u, v} R) : C.d 0 C.one = 0 := by
  have hu : (C.mul 0 0 C.one C.one : C.X 0) = C.one := C.one_mul 0 C.one
  have hd : C.d 0 (C.mul 0 0 C.one C.one) =
      cast (congrArg (fun i : ℤ ↦ (C.X i : Type v)) (add_zero (1 : ℤ)))
        (C.mul 1 0 (C.d 0 C.one) C.one) +
      cast (congrArg (fun i : ℤ ↦ (C.X i : Type v)) (zero_add (1 : ℤ)))
        (C.mul 0 1 C.one (C.d 0 C.one)) := by
    have h := C.leibniz 0 0 C.one C.one
    simp only [Int.negOnePow_zero, one_smul] at h
    convert! h using 1 <;> norm_num
  have he : C.d 0 C.one = C.d 0 C.one + C.d 0 C.one :=
    (congrArg (fun x : C.X 0 ↦ C.d 0 x) hu.symm).trans
      (hd.trans (congrArg₂ (fun x y : C.X 1 ↦ x + y)
        (C.mul_one 1 (C.d 0 C.one)) (C.one_mul 1 (C.d 0 C.one))))
  exact (add_left_cancel (show C.d 0 C.one + 0 = C.d 0 C.one + C.d 0 C.one by
    simpa only [add_zero] using he)).symm

/-- The summand containing a degree-`i` element of `A` and the unit of `B` has total
degree `i` in `A ⊗[R] B`. -/
theorem leftFactorDegree (i : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (i, 0) = i := by
  change i + 0 = i
  exact add_zero i

/-- Include a homogeneous element of `A` in the left factor of `A ⊗[R] B`. -/
def leftFactor {i : ℤ} (a : A.X i) :
    (CochainDGAlgebra.tensorProduct A B).X i :=
  (summandInclusion A B i 0 i (leftFactorDegree i)).hom (a ⊗ₜ[R] B.one)

/-- The left-factor inclusion `A.X i ⟶ (A ⊗[R] B).X i` as an `R`-linear map. -/
def leftFactorLinearMap (i : ℤ) : A.X i →ₗ[R]
    (CochainDGAlgebra.tensorProduct A B).X i where
  toFun := leftFactor A B
  map_add' := by
    intro x y
    simp only [leftFactor, TensorProduct.add_tmul, map_add]
  map_smul' := by
    intro r x
    simp [leftFactor, TensorProduct.smul_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical DGA homomorphism `A ⟶ A ⊗[R] B` obtained by tensoring with the
unit of `B`. -/
@[stacks 0BYZ "left factor of a tensor product differential graded algebra"]
def leftFactorHom : CochainDGAlgebra.Hom A
    (CochainDGAlgebra.tensorProduct A B) where
  map := leftFactorLinearMap A B
  comm_d := by
    intro i j h
    have hB := unit_closed B
    change i + 1 = j at h
    subst j
    change (B.toCochainComplex.d 0 1).hom B.one = 0 at hB
    ext x
    have hd := congrArg (fun f ↦ f.hom (x ⊗ₜ[R] B.one))
      (d_summand A B i 0 i (add_zero i))
    simpa [leftFactorLinearMap, leftFactor, ModuleCat.hom_comp,
      ModuleCat.TensorProduct.map, hB] using hd
  map_one := rfl
  map_mul := by
    intro n m a b
    have hu := B.one_mul 0 B.one
    change B.mul 0 0 B.one B.one = B.one at hu
    have h := mul_summand A B n 0 n (add_zero n) m 0 m (add_zero m) a B.one b B.one
    rw [hu] at h
    simpa [leftFactorLinearMap, leftFactor] using h.symm

/-- The left-factor DGA homomorphism evaluates by tensoring with the unit of `B`. -/
@[simp]
theorem leftFactorHom_apply (i : ℤ) (a : A.X i) :
    leftFactorHom A B i a = leftFactor A B a := rfl

/-- The summand containing the unit of `A` and a degree-`j` element of `B` has total
degree `j` in `A ⊗[R] B`. -/
theorem rightFactorDegree (j : ℤ) :
    (up ℤ).π (up ℤ) (up ℤ) (0, j) = j := by
  change 0 + j = j
  exact zero_add j

/-- Include a homogeneous element of `B` in the right factor of `A ⊗[R] B`. -/
def rightFactor {j : ℤ} (b : B.X j) :
    (CochainDGAlgebra.tensorProduct A B).X j :=
  (summandInclusion A B 0 j j (rightFactorDegree j)).hom (A.one ⊗ₜ[R] b)

/-- The right-factor inclusion `B.X j ⟶ (A ⊗[R] B).X j` as an `R`-linear map. -/
def rightFactorLinearMap (j : ℤ) : B.X j →ₗ[R]
    (CochainDGAlgebra.tensorProduct A B).X j where
  toFun := rightFactor A B
  map_add' := by
    intro x y
    simp only [rightFactor, TensorProduct.tmul_add, map_add]
  map_smul' := by
    intro r x
    simp [rightFactor]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical DGA homomorphism `B ⟶ A ⊗[R] B` obtained by tensoring with the
unit of `A`. -/
@[stacks 0BZ4 "right factor of a tensor product differential graded algebra"]
def rightFactorHom : CochainDGAlgebra.Hom B
    (CochainDGAlgebra.tensorProduct A B) where
  map := rightFactorLinearMap A B
  comm_d := by
    intro i j h
    have hA := unit_closed A
    change i + 1 = j at h
    subst j
    change (A.toCochainComplex.d 0 1).hom A.one = 0 at hA
    ext x
    have hd := congrArg (fun f ↦ f.hom (A.one ⊗ₜ[R] x))
      (d_summand A B 0 i i (zero_add i))
    simpa [rightFactorLinearMap, rightFactor, ModuleCat.hom_comp,
      ModuleCat.TensorProduct.map, hA] using hd
  map_one := rfl
  map_mul := by
    intro n m a b
    have hu := A.one_mul 0 A.one
    change A.mul 0 0 A.one A.one = A.one at hu
    have h := mul_summand A B 0 n n (zero_add n) 0 m m (zero_add m) A.one a A.one b
    rw [hu] at h
    simpa [rightFactorLinearMap, rightFactor] using h.symm

/-- The right-factor DGA homomorphism evaluates by tensoring with the unit of `A`. -/
@[simp]
theorem rightFactorHom_apply (j : ℤ) (b : B.X j) :
    rightFactorHom A B j b = rightFactor A B b := rfl

end Tensor

namespace Tensor

variable (A : CochainDGAlgebra.{u, v} R)

/-- Multiplication on one homogeneous summand of the total complex `A ⊗[R] A`, transported
to the specified total degree. -/
def multiplicationComponent (p q n : ℤ)
    (h : (up ℤ).π (up ℤ) (up ℤ) (p, q) = n) :
    baseTensor (R := R) (A.X p) (A.X q) ⟶ A.X n :=
  mulHom A p q ≫ eqToHom
    (congrArg A.X ((totalDegree p q).symm.trans h))

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication in a cochain DGA, bundled as the canonical cochain map
`A.toCochainComplex ⊗ A.toCochainComplex ⟶ A.toCochainComplex`. -/
@[stacks 0BZ4 "multiplication map of a cochain differential graded algebra"]
noncomputable def multiplicationMap : complex A A ⟶ A.toCochainComplex where
  f n := mapBifunctorDesc (K₁ := A.toCochainComplex) (K₂ := A.toCochainComplex)
    (F := baseBifunctor (R := R)) (c := up ℤ)
    (fun p q h ↦ multiplicationComponent A p q n h)
  comm' := by
    intro n n' hnn'
    change n + 1 = n' at hnn'
    subst n'
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = n at hpq
    subst n
    change summandInclusion A A p q (p + q) (totalDegree p q) ≫
        mapBifunctorDesc (fun i j h ↦ multiplicationComponent A i j (p + q) h) ≫
          A.toCochainComplex.d (p + q) (p + q + 1) =
      summandInclusion A A p q (p + q) (totalDegree p q) ≫
        (A ⊗[R] A).d (p + q) ≫
          mapBifunctorDesc (fun i j h ↦ multiplicationComponent A i j (p + q + 1) h)
    dsimp only [summandInclusion]
    rw [← Category.assoc, ι_mapBifunctorDesc, ← Category.assoc,
      tensorProduct_d_on_summand A A p q]
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc,
      summandInclusion, ι_mapBifunctorDesc]
    have transport {i j : ℤ} (h : i = j) (x : A.X i) :
        (eqToHom (congrArg A.X h)).hom x =
          cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) x := by
      subst j
      rfl
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    simp [multiplicationComponent, mulHom, ModuleCat.hom_comp,
      ModuleCat.TensorProduct.map, ModuleCat.TensorProduct.lift]
    change A.d (p + q) (A.mul p q x y) =
      (eqToHom (congrArg A.X (CochainDGAlgebra.leftLeibnizIndex p q))).hom
          (A.mul (p + 1) q (A.d p x) y) +
        p.negOnePow •
          (eqToHom (congrArg A.X (CochainDGAlgebra.rightLeibnizIndex p q))).hom
            (A.mul p (q + 1) x (A.d q y))
    rw [transport (CochainDGAlgebra.leftLeibnizIndex p q),
      transport (CochainDGAlgebra.rightLeibnizIndex p q)]
    exact A.leibniz p q x y

end Tensor

namespace Hom

variable {A A' C : CochainDGAlgebra.{u, v} R}
  {B B' C' : CochainDGAlgebra.{u, w} R}

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring two DGA homomorphisms preserves the tensor-product unit. -/
theorem tensorProduct_map_one (f : Hom A A') (g : Hom B B') :
    (HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
      (Tensor.baseBifunctor (R := R)) (up ℤ)).f 0 (Tensor.one A B) =
        Tensor.one A' B' := by
  change (Tensor.summandInclusion A B 0 0 0 Tensor.zeroTotalDegree ≫
    (mapBifunctorMap f.toCochainMap g.toCochainMap
      (Tensor.baseBifunctor (R := R)) (up ℤ)).f 0).hom (A.one ⊗ₜ[R] B.one) = _
  dsimp only [Tensor.summandInclusion]
  rw [ι_mapBifunctorMap]
  simp [Tensor.one, Tensor.baseBifunctor, ModuleCat.TensorProduct.functor,
    ModuleCat.TensorProduct.map, toCochainMap, f.map_one, g.map_one,
    ModuleCat.hom_comp] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring two DGA homomorphisms preserves Koszul multiplication. -/
theorem tensorProduct_map_mul (f : Hom A A') (g : Hom B B') (n m : ℤ)
    (a : (Tensor.complex A B).X n) (b : (Tensor.complex A B).X m) :
    (HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
      (Tensor.baseBifunctor (R := R)) (up ℤ)).f (n + m)
        (Tensor.mul A B n m a b) =
      Tensor.mul A' B' n m
        ((HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
          (Tensor.baseBifunctor (R := R)) (up ℤ)).f n a)
        ((HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
          (Tensor.baseBifunctor (R := R)) (up ℤ)).f m b) := by
  let H := mapBifunctorMap f.toCochainMap g.toCochainMap
    (Tensor.baseBifunctor (R := R)) (up ℤ)
  have hcalc (p q n : ℤ) (hpq : p + q = n) (x : A.X p) (y : B.X q) :
      (H.f n).hom ((Tensor.summandInclusion A B p q n hpq).hom (x ⊗ₜ[R] y)) =
        (Tensor.summandInclusion A' B' p q n hpq).hom (f p x ⊗ₜ[R] g q y) := by
    change (Tensor.summandInclusion A B p q n hpq ≫ H.f n).hom (x ⊗ₜ[R] y) = _
    dsimp only [Tensor.summandInclusion, H]
    rw [ι_mapBifunctorMap]
    simp [Tensor.baseBifunctor, ModuleCat.TensorProduct.functor,
      ModuleCat.TensorProduct.map, toCochainMap, ModuleCat.hom_comp] <;> rfl
  let L := (Tensor.mul A B n m).compr₂ (H.f (n + m)).hom
  let K := ((Tensor.mul A' B' n m).compl₂ (H.f m).hom).comp (H.f n).hom
  have h : ModuleCat.ofHom L = ModuleCat.ofHom K := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = n at hpq
    subst n
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change L ((Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q)).hom
      (x ⊗ₜ[R] y)) = K ((Tensor.summandInclusion A B p q (p + q)
        (Tensor.totalDegree p q)).hom (x ⊗ₜ[R] y))
    suffices h' : ModuleCat.ofHom (L ((Tensor.summandInclusion A B p q (p + q)
          (Tensor.totalDegree p q)).hom (x ⊗ₜ[R] y))) =
        ModuleCat.ofHom (K ((Tensor.summandInclusion A B p q (p + q)
          (Tensor.totalDegree p q)).hom (x ⊗ₜ[R] y))) from congrArg ModuleCat.Hom.hom h'
    apply mapBifunctor.hom_ext
    intro p' q' hp'q'
    change p' + q' = m at hp'q'
    subst m
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x' y'
    change (H.f ((p + q) + (p' + q'))).hom
        ((A ⊗[R] B).mul (p + q) (p' + q')
          ((Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q)).hom
            (x ⊗ₜ[R] y))
          ((Tensor.summandInclusion A B p' q' (p' + q') (Tensor.totalDegree p' q')).hom
            (x' ⊗ₜ[R] y'))) =
      (A' ⊗[R] B').mul (p + q) (p' + q')
        ((H.f (p + q)).hom ((Tensor.summandInclusion A B p q (p + q)
          (Tensor.totalDegree p q)).hom (x ⊗ₜ[R] y)))
        ((H.f (p' + q')).hom ((Tensor.summandInclusion A B p' q' (p' + q')
          (Tensor.totalDegree p' q')).hom (x' ⊗ₜ[R] y')))
    rw [tensorProduct_mul_pure A B p q p' q' x y x' y']
    simp only [map_smul, hcalc]
    rw [tensorProduct_mul_pure A' B' p q p' q' (f p x) (g q y) (f p' x') (g q' y')]
    rw [f.map_mul, g.map_mul]
  exact congrArg (fun k ↦ k a b) (congrArg ModuleCat.Hom.hom h)

/-- The tensor product of two cochain-DGA homomorphisms. -/
@[stacks 065W "tensor product of cochain-DGA homomorphisms"]
noncomputable def tensorProduct (f : Hom A A') (g : Hom B B') :
    Hom (CochainDGAlgebra.tensorProduct A B) (CochainDGAlgebra.tensorProduct A' B') where
  map n := ((HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
    (Tensor.baseBifunctor (R := R)) (up ℤ)).f n).hom
  comm_d := by
    intro i j _
    exact congrArg ModuleCat.Hom.hom
      ((HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
        (Tensor.baseBifunctor (R := R)) (up ℤ)).comm i j)
  map_one := tensorProduct_map_one f g
  map_mul := tensorProduct_map_mul f g

/-- The underlying cochain map of a tensor-product DGA homomorphism is the canonical tensor map. -/
@[simp]
theorem tensorProduct_toCochainMap (f : Hom A A') (g : Hom B B') :
    (tensorProduct f g).toCochainMap =
      HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
        (Tensor.baseBifunctor (R := R)) (up ℤ) := by
  ext n
  rfl

/-- A tensor-product DGA homomorphism acts by the canonical tensor map in each degree. -/
@[simp]
theorem tensorProduct_apply (f : Hom A A') (g : Hom B B') (n : ℤ)
    (x : (Tensor.complex A B).X n) :
    tensorProduct f g n x =
      (HomologicalComplex.mapBifunctorMap f.toCochainMap g.toCochainMap
        (Tensor.baseBifunctor (R := R)) (up ℤ)).f n x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A tensor-product DGA homomorphism maps an included pure tensor componentwise. -/
@[simp]
theorem tensorProduct_apply_pure (f : Hom A A') (g : Hom B B') (p q : ℤ)
    (a : A.X p) (b : B.X q) :
    tensorProduct f g (p + q)
        ((Tensor.summandInclusion A B p q (p + q)
          (Tensor.totalDegree p q)).hom (a ⊗ₜ[R] b)) =
      (Tensor.summandInclusion A' B' p q (p + q)
        (Tensor.totalDegree p q)).hom (f p a ⊗ₜ[R] g q b) := by
  change (Tensor.summandInclusion A B p q (p + q) (Tensor.totalDegree p q) ≫
    (mapBifunctorMap f.toCochainMap g.toCochainMap
      (Tensor.baseBifunctor (R := R)) (up ℤ)).f (p + q)).hom (a ⊗ₜ[R] b) = _
  dsimp only [Tensor.summandInclusion]
  rw [ι_mapBifunctorMap]
  simp [Tensor.baseBifunctor, ModuleCat.TensorProduct.functor,
    ModuleCat.TensorProduct.map, toCochainMap, ModuleCat.hom_comp] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring identity DGA homomorphisms gives the identity. -/
@[simp]
theorem tensorProduct_id (A : CochainDGAlgebra.{u, v} R)
    (B : CochainDGAlgebra.{u, w} R) :
    tensorProduct (Hom.id A) (Hom.id B) = Hom.id (CochainDGAlgebra.tensorProduct A B) := by
  apply Hom.ext_map
  intro n
  change ((mapBifunctorMap (Hom.id A).toCochainMap (Hom.id B).toCochainMap
    (Tensor.baseBifunctor (R := R)) (up ℤ)).f n).hom =
      (𝟙 _ : (Tensor.complex A B).X n ⟶ (Tensor.complex A B).X n).hom
  apply congrArg ModuleCat.Hom.hom
  apply mapBifunctor.hom_ext
  intro p q hpq
  simp [tensorProduct, Tensor.baseBifunctor, ModuleCat.TensorProduct.functor,
    ModuleCat.TensorProduct.map, id, toCochainMap] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tensor products of DGA homomorphisms preserve composition in both variables. -/
@[simp]
theorem tensorProduct_comp
    (f₂ : Hom A' C) (f₁ : Hom A A') (g₂ : Hom B' C') (g₁ : Hom B B') :
    tensorProduct (Hom.comp f₂ f₁) (Hom.comp g₂ g₁) =
      Hom.comp (tensorProduct f₂ g₂) (tensorProduct f₁ g₁) := by
  apply Hom.ext_map
  intro n
  change ((mapBifunctorMap (Hom.comp f₂ f₁).toCochainMap (Hom.comp g₂ g₁).toCochainMap
    (Tensor.baseBifunctor (R := R)) (up ℤ)).f n).hom =
      ((mapBifunctorMap f₁.toCochainMap g₁.toCochainMap
        (Tensor.baseBifunctor (R := R)) (up ℤ)).f n ≫
       (mapBifunctorMap f₂.toCochainMap g₂.toCochainMap
        (Tensor.baseBifunctor (R := R)) (up ℤ)).f n).hom
  apply congrArg ModuleCat.Hom.hom
  apply mapBifunctor.hom_ext
  intro p q hpq
  simp only [Category.assoc, ι_mapBifunctorMap, ι_mapBifunctorMap_assoc]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  simp [Tensor.baseBifunctor, ModuleCat.TensorProduct.functor,
    ModuleCat.TensorProduct.map, comp, toCochainMap, ModuleCat.hom_comp,
    LinearMap.comp_apply]

end Hom

namespace Tensor

/-- The tensor product is a bifunctor in the two cochain-DGA variables, with the output carrier
universe formed by `max v w`. -/
@[stacks 065W "bifunctorial tensor product of cochain DGAs"]
noncomputable def tensorFunctor :
    CochainDGAlgebra.{u, v} R ⥤
      CochainDGAlgebra.{u, w} R ⥤ CochainDGAlgebra.{u, max v w} R where
  obj A :=
    { obj := fun B ↦ CochainDGAlgebra.tensorProduct A B
      map := fun f ↦ CochainDGAlgebra.Hom.tensorProduct (CochainDGAlgebra.Hom.id A) f
      map_id := by
        intro B
        exact Hom.tensorProduct_id A B
      map_comp := by
        intro B B' B'' f g
        change Hom.tensorProduct (Hom.id A) (Hom.comp g f) =
          Hom.comp (Hom.tensorProduct (Hom.id A) g) (Hom.tensorProduct (Hom.id A) f)
        rw [← Hom.tensorProduct_comp]
        rfl }
  map f :=
    { app := fun B ↦ CochainDGAlgebra.Hom.tensorProduct f (CochainDGAlgebra.Hom.id B)
      naturality := by
        intro B B' g
        change Hom.comp (Hom.tensorProduct f (Hom.id B'))
            (Hom.tensorProduct (Hom.id _) g) =
          Hom.comp (Hom.tensorProduct (Hom.id _) g) (Hom.tensorProduct f (Hom.id B))
        rw [← Hom.tensorProduct_comp, ← Hom.tensorProduct_comp]
        rfl }
  map_id := by
    intro A
    apply NatTrans.ext
    funext B
    exact Hom.tensorProduct_id A B
  map_comp := by
    intro A A' A'' f g
    apply NatTrans.ext
    funext B
    change Hom.tensorProduct (Hom.comp g f) (Hom.id B) =
      Hom.comp (Hom.tensorProduct g (Hom.id B)) (Hom.tensorProduct f (Hom.id B))
    rw [← Hom.tensorProduct_comp]
    rfl

/-- The tensor bifunctor acts on objects by the canonical DGA tensor product. -/
@[simp]
theorem tensorFunctor_obj (A : CochainDGAlgebra.{u, v} R)
    (B : CochainDGAlgebra.{u, w} R) :
    ((tensorFunctor (R := R)).obj A).obj B = CochainDGAlgebra.tensorProduct A B := rfl

/-- The tensor bifunctor acts on a morphism in its second variable by the tensor homomorphism. -/
@[simp]
theorem tensorFunctor_obj_map (A : CochainDGAlgebra.{u, v} R)
    {B B' : CochainDGAlgebra.{u, w} R} (g : B ⟶ B') :
    ((tensorFunctor (R := R)).obj A).map g =
      CochainDGAlgebra.Hom.tensorProduct (CochainDGAlgebra.Hom.id A) g := rfl

/-- The tensor bifunctor acts on a morphism in its first variable by the tensor homomorphism. -/
@[simp]
theorem tensorFunctor_map_app {A A' : CochainDGAlgebra.{u, v} R}
    (f : A ⟶ A') (B : CochainDGAlgebra.{u, w} R) :
    ((tensorFunctor (R := R)).map f).app B =
      CochainDGAlgebra.Hom.tensorProduct f (CochainDGAlgebra.Hom.id B) := rfl

end Tensor

end CochainDGAlgebra
