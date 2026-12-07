module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular

/-!
# Pontryagin duals of differential graded modules

This file constructs the character dual of a left differential graded module as a right
differential graded module.  The construction is contravariantly functorial and supplies the
distinguished right module `Aᵛ` used by property I.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- The target degree of the differential on the character dual. -/
@[stacks 0FQD "degree transport for the Pontryagin-dual differential"]
theorem pontryaginDual_d_index (n : ℤ) : -(n + 1) + 1 = -n :=
  (congrArg (fun z : ℤ ↦ z + 1) (neg_add n 1)).trans (neg_add_cancel_right (-n) 1)

/-- The target degree of the left action used to define the right action on the character
dual. -/
@[stacks 0FQD "degree transport for the Pontryagin-dual action"]
theorem pontryaginDual_smul_index (p i : ℤ) : i + -(p + i) = -p :=
  (congrArg (fun z : ℤ ↦ i + z) (neg_add_rev p i)).trans
    (add_neg_cancel_left i (-p))

/-- The differential on the character dual, namely `-(-1)^n` times precomposition with the
differential of the original module. -/
@[stacks 0FQD "character-dual differential"]
def pontryaginDualD (M : LeftDifferentialGradedModule.{u, w} A) (n : ℤ) :
    CharacterModule (M.X (-n)) →ₗ[R] CharacterModule (M.X (-(n + 1))) :=
  (-(n.negOnePow : R)) • CharacterModule.dual
    (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_d_index n)) (M.d (-(n + 1))))

/-- The value of the right action on the character dual, obtained by precomposition with the
left action on the original module. -/
@[stacks 0FQD "character-dual action value"]
def pontryaginDualSmulValue (M : LeftDifferentialGradedModule.{u, w} A)
    (p i : ℤ) (f : CharacterModule (M.X (-p))) (a : A.X i) :
    CharacterModule (M.X (-(p + i))) :=
  CharacterModule.dual
    (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_smul_index p i))
      (M.smul i (-(p + i)) a)) f

private theorem pontryaginDual_cast_add {P Q Q' : ModuleCat.{w} R}
    (h : Q = Q') (f g : P →ₗ[R] Q) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem pontryaginDual_cast_smul {P Q Q' : ModuleCat.{w} R}
    (h : Q = Q') (r : R) (f : P →ₗ[R] Q) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

private theorem pontryaginDual_cast_apply {P Q Q' : ModuleCat.{w} R}
    (h : Q = Q') (f : P →ₗ[R] Q) (x : P) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{w} R ↦ (X : Type w)) h) (f x) := by
  cases h
  rfl

private theorem pontryaginDual_cast_hom (P Q : ℤ → ModuleCat.{w} R)
    (f : ∀ n, P n →ₗ[R] Q n) {i j : ℤ} (h : i = j) (x : P i) :
    f j (cast (congrArg (fun n ↦ (P n : Type w)) h) x) =
      cast (congrArg (fun n ↦ (Q n : Type w)) h) (f i x) := by
  cases h
  rfl

/-- The character-dual action is additive in the algebra variable. -/
theorem pontryaginDualSmulValue_add_right
    (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ)
    (f : CharacterModule (M.X (-p))) (a b : A.X i) :
    pontryaginDualSmulValue M p i f (a + b) =
      pontryaginDualSmulValue M p i f a + pontryaginDualSmulValue M p i f b := by
  unfold pontryaginDualSmulValue
  rw [map_add, pontryaginDual_cast_add]
  ext x
  exact f.map_add _ _

/-- The character-dual action is linear in the algebra variable. -/
theorem pontryaginDualSmulValue_smul_right
    (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ)
    (f : CharacterModule (M.X (-p))) (r : R) (a : A.X i) :
    pontryaginDualSmulValue M p i f (r • a) =
      r • pontryaginDualSmulValue M p i f a := by
  unfold pontryaginDualSmulValue
  rw [map_smul, pontryaginDual_cast_smul]
  ext x
  change f (r • _) = f ((ModuleCat.castLinearMap _ (M.smul i (-(p + i)) a)) (r • x))
  exact congrArg f ((ModuleCat.castLinearMap _ (M.smul i (-(p + i)) a)).map_smul r x).symm

/-- Right multiplication by a fixed character in the Pontryagin dual. -/
@[stacks 0FQD "character-dual right action map"]
def pontryaginDualSmulRight (M : LeftDifferentialGradedModule.{u, w} A)
    (p i : ℤ) (f : CharacterModule (M.X (-p))) :
    A.X i →ₗ[R] CharacterModule (M.X (-(p + i))) where
  toFun := pontryaginDualSmulValue M p i f
  map_add' := pontryaginDualSmulValue_add_right M p i f
  map_smul' := pontryaginDualSmulValue_smul_right M p i f

/-- The character-dual action is additive in the character variable. -/
theorem pontryaginDualSmulRight_add
    (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ)
    (f g : CharacterModule (M.X (-p))) :
    pontryaginDualSmulRight M p i (f + g) =
      pontryaginDualSmulRight M p i f + pontryaginDualSmulRight M p i g := by
  apply LinearMap.ext
  intro a
  simp [pontryaginDualSmulRight, pontryaginDualSmulValue, map_add]

/-- The character-dual action is linear in the character variable. -/
theorem pontryaginDualSmulRight_smul
    (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ)
    (r : R) (f : CharacterModule (M.X (-p))) :
    pontryaginDualSmulRight M p i (r • f) =
      r • pontryaginDualSmulRight M p i f := by
  apply LinearMap.ext
  intro a
  simp [pontryaginDualSmulRight, pontryaginDualSmulValue, map_smul]

/-- The homogeneous right action on the Pontryagin dual of a left DG module. -/
@[stacks 0FQD "character-dual homogeneous action"]
def pontryaginDualSmul (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ) :
    CharacterModule (M.X (-p)) →ₗ[R]
      A.X i →ₗ[R] CharacterModule (M.X (-(p + i))) where
  toFun := pontryaginDualSmulRight M p i
  map_add' := pontryaginDualSmulRight_add M p i
  map_smul' := pontryaginDualSmulRight_smul M p i

private theorem pontryaginDual_d_cast_sq (M : LeftDifferentialGradedModule.{u, w} A)
    (i j k : ℤ) (h₁ : i + 1 = j) (h₂ : j + 1 = k) (x : M.X i) :
    ModuleCat.castLinearMap (congrArg M.X h₂) (M.d j)
      (ModuleCat.castLinearMap (congrArg M.X h₁) (M.d i) x) = 0 := by
  subst j
  subst k
  exact M.d_sq i x

/-- Two differentials of the character dual vanish, by precomposition with the original
square-zero differential. -/
theorem pontryaginDualD_sq (M : LeftDifferentialGradedModule.{u, w} A)
    (n : ℤ) (c : CharacterModule (M.X (-n))) :
    pontryaginDualD M (n + 1) (pontryaginDualD M n c) = 0 := by
  unfold pontryaginDualD
  simp only [LinearMap.smul_apply]
  rw [map_smul]
  have hz : CharacterModule.dual
      (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_d_index (n + 1)))
        (M.d (-((n + 1) + 1))))
      (CharacterModule.dual
        (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_d_index n))
          (M.d (-(n + 1)))) c) = 0 := by
    ext x
    change c (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_d_index n))
      (M.d (-(n + 1)))
      (ModuleCat.castLinearMap (congrArg M.X (pontryaginDual_d_index (n + 1)))
        (M.d (-(n + 1 + 1))) x)) = 0
    rw [pontryaginDual_d_cast_sq M _ _ _ (pontryaginDual_d_index (n + 1))
      (pontryaginDual_d_index n), map_zero]
  rw [hz, smul_zero, smul_zero]

private theorem pontryaginDual_cast_action (M : LeftDifferentialGradedModule.{u, w} A)
    (i : ℤ) {j k : ℤ} (h : j = k) (a : A.X i) (x : M.X j) :
    M.smul i k a (cast (congrArg (fun n ↦ (M.X n : Type w)) h) x) =
      cast (congrArg (fun n ↦ (M.X n : Type w)) (congrArg (i + ·) h))
        (M.smul i j a x) := by
  cases h
  rfl

private theorem pontryaginDual_unit (M : LeftDifferentialGradedModule.{u, w} A)
    (q s : ℤ) (h : q = s) (h₀ : 0 + q = s) (r : R)
    (c : CharacterModule (M.X s)) :
    CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₀)
      (M.smul 0 q (r • A.one))) c =
      cast (congrArg (fun n ↦ CharacterModule (M.X n)) h.symm) (r • c) := by
  subst h
  ext x
  change c (ModuleCat.castLinearMap _ (M.smul 0 q (r • A.one)) x) = c (r • x)
  rw [pontryaginDual_cast_apply, M.smul_one, cast_cast]
  rfl

private theorem pontryaginDual_product (M : LeftDifferentialGradedModule.{u, w} A)
    (i j q q' r s : ℤ) (h : q' = q) (h₁ : j + q' = r) (h₂ : i + r = s)
    (h₃ : (i + j) + q = s) (a : A.X i) (b : A.X j)
    (c : CharacterModule (M.X s)) :
    CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₃)
      (M.smul (i + j) q (A.mul i j a b))) c =
      cast (congrArg (fun n ↦ CharacterModule (M.X n)) h)
        (CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₁) (M.smul j q' b))
          (CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₂) (M.smul i r a)) c)) := by
  subst q'
  ext x
  change c (ModuleCat.castLinearMap _ (M.smul (i + j) q (A.mul i j a b)) x) =
    c (ModuleCat.castLinearMap _ (M.smul i r a)
      (ModuleCat.castLinearMap _ (M.smul j q b) x))
  apply congrArg c
  rw [pontryaginDual_cast_apply, pontryaginDual_cast_apply, pontryaginDual_cast_apply, M.smul_mul,
    pontryaginDual_cast_action M i h₁]
  simp only [cast_cast]

private theorem pontryaginDual_leibniz (M : LeftDifferentialGradedModule.{u, w} A)
    (i q r s t : ℤ) (h₁ : i + q = r) (h₂ : q + 1 = s) (h₃ : r + 1 = t)
    (h₄ : (i + 1) + q = t) (h₅ : i + s = t) (a : A.X i) (x : M.X q) :
    ModuleCat.castLinearMap (congrArg M.X h₃) (M.d r)
        (ModuleCat.castLinearMap (congrArg M.X h₁) (M.smul i q a) x) =
      ModuleCat.castLinearMap (congrArg M.X h₄) (M.smul (i + 1) q (A.d i a)) x +
        (i.negOnePow : R) • ModuleCat.castLinearMap (congrArg M.X h₅) (M.smul i s a)
          (ModuleCat.castLinearMap (congrArg M.X h₂) (M.d q) x) := by
  subst h₁
  subst h₂
  subst h₃
  simpa only [pontryaginDual_cast_apply, cast_eq] using M.comm_d i q a x

private theorem pontryaginDual_dual_leibniz (M : LeftDifferentialGradedModule.{u, w} A)
    (p i q q' q'' r s t : ℤ) (h : q' = q) (h' : q'' = q)
    (h₁ : i + q' = r) (h₂ : q + 1 = s) (h₃ : r + 1 = t)
    (h₄ : (i + 1) + q'' = t) (h₅ : i + s = t) (a : A.X i)
    (c : CharacterModule (M.X t)) :
    (-((p + i).negOnePow : R)) •
      CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₂) (M.d q))
        (CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₅) (M.smul i s a)) c) =
      cast (congrArg (fun n ↦ CharacterModule (M.X n)) h)
        (CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₁) (M.smul i q' a))
          ((-(p.negOnePow : R)) •
            CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₃) (M.d r)) c)) +
      (p.negOnePow : R) • cast (congrArg (fun n ↦ CharacterModule (M.X n)) h')
        (CharacterModule.dual (ModuleCat.castLinearMap (congrArg M.X h₄)
          (M.smul (i + 1) q'' (A.d i a))) c) := by
  subst q'
  subst q''
  ext x
  let tA := ModuleCat.castLinearMap (congrArg M.X h₅) (M.smul i s a)
  let tD := ModuleCat.castLinearMap (congrArg M.X h₂) (M.d q)
  let uA := ModuleCat.castLinearMap (congrArg M.X h₁) (M.smul i q a)
  let uD := ModuleCat.castLinearMap (congrArg M.X h₃) (M.d r)
  let vA := ModuleCat.castLinearMap (congrArg M.X h₄) (M.smul (i + 1) q (A.d i a))
  have hL : uD (uA x) = vA x + (i.negOnePow : R) • tA (tD x) :=
    pontryaginDual_leibniz M i q r s t h₁ h₂ h₃ h₄ h₅ a x
  change c (tA (tD ((-((p + i).negOnePow : R)) • x))) =
    c (uD ((-(p.negOnePow : R)) • uA x)) + c (vA ((p.negOnePow : R) • x))
  rw [tD.map_smul, tA.map_smul, uD.map_smul, vA.map_smul]
  refine (congrArg c ?_).trans (c.map_add _ _)
  rw [hL, smul_add, smul_smul]
  simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul, neg_mul, neg_smul]
  abel

/-- Section 22.19 (0FQD): the Pontryagin dual of a left differential graded `A`-module, as a
right differential graded `A`-module. -/
@[stacks 0FQD "Pontryagin dual of a left differential graded module"]
def pontryaginDual (M : LeftDifferentialGradedModule.{u, w} A) :
    DifferentialGradedModule.{u, w} A where
  X n := ModuleCat.of R (CharacterModule (M.X (-n)))
  d := pontryaginDualD M
  smul := pontryaginDualSmul M
  d_sq := pontryaginDualD_sq M
  smul_one := by
    intro r p c
    exact pontryaginDual_unit M (-(p + 0)) (-p) (by omega)
      (pontryaginDual_smul_index p 0) r c
  smul_mul := by
    intro p i j c a b
    exact pontryaginDual_product M i j (-(p + (i + j))) (-((p + i) + j)) (-(p + i)) (-p)
      (by omega) (pontryaginDual_smul_index (p + i) j) (pontryaginDual_smul_index p i)
      (pontryaginDual_smul_index p (i + j)) a b c
  comm_d := by
    intro p i c a
    exact pontryaginDual_dual_leibniz M p i (-(p + i + 1)) (-((p + 1) + i))
      (-(p + (i + 1))) (-(p + 1)) (-(p + i)) (-p) (by omega) (by omega)
      (pontryaginDual_smul_index (p + 1) i) (pontryaginDual_d_index (p + i))
      (pontryaginDual_d_index p) (pontryaginDual_smul_index p (i + 1))
      (pontryaginDual_smul_index p i) a c

/-- The degree-`n` component of the Pontryagin dual is the character module of degree `-n`. -/
@[simp]
theorem pontryaginDual_X (M : LeftDifferentialGradedModule.{u, w} A) (n : ℤ) :
    (pontryaginDual M).X n = ModuleCat.of R (CharacterModule (M.X (-n))) := rfl

/-- The differential of the Pontryagin dual is explicit precomposition with the original
differential, with the Hom-complex sign. -/
@[simp]
theorem pontryaginDual_d (M : LeftDifferentialGradedModule.{u, w} A) (n : ℤ) :
    (pontryaginDual M).d n = pontryaginDualD M n := rfl

/-- The right action on the Pontryagin dual is explicit precomposition with the original left
action. -/
@[simp]
theorem pontryaginDual_smul (M : LeftDifferentialGradedModule.{u, w} A) (p i : ℤ) :
    (pontryaginDual M).smul p i = pontryaginDualSmul M p i := rfl

/-- A left-DG-module morphism induces a morphism of Pontryagin duals in the reverse direction. -/
@[stacks 0FQD "map on character duals"]
def pontryaginDualMap {M N : LeftDifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    pontryaginDual N ⟶ pontryaginDual M where
  hom n := CharacterModule.dual (f.hom (-n))
  comm_d := by
    intro n c
    change CharacterModule (N.X (-n)) at c
    change CharacterModule.dual (f.hom (-(n + 1))) (pontryaginDualD N n c) =
      pontryaginDualD M n (CharacterModule.dual (f.hom (-n)) c)
    unfold pontryaginDualD
    simp only [LinearMap.smul_apply]
    rw [map_smul]
    congr 1
    ext x
    change c (ModuleCat.castLinearMap _ (N.d (-(n + 1))) (f.hom (-(n + 1)) x)) =
      c (f.hom (-n) (ModuleCat.castLinearMap _ (M.d (-(n + 1))) x))
    apply congrArg c
    rw [pontryaginDual_cast_apply, pontryaginDual_cast_apply,
      pontryaginDual_cast_hom M.X N.X f.hom (pontryaginDual_d_index n), f.comm_d]
  comm_smul := by
    intro p i c a
    change CharacterModule (N.X (-p)) at c
    change CharacterModule.dual (f.hom (-(p + i))) (pontryaginDualSmulValue N p i c a) =
      pontryaginDualSmulValue M p i (CharacterModule.dual (f.hom (-p)) c) a
    ext x
    change c (ModuleCat.castLinearMap _ (N.smul i (-(p + i)) a)
        (f.hom (-(p + i)) x)) =
      c (f.hom (-p) (ModuleCat.castLinearMap _ (M.smul i (-(p + i)) a) x))
    apply congrArg c
    rw [pontryaginDual_cast_apply, pontryaginDual_cast_apply,
      pontryaginDual_cast_hom M.X N.X f.hom (pontryaginDual_smul_index p i), f.comm_smul]

/-- The map on Pontryagin duals is degreewise precomposition. -/
@[simp]
theorem pontryaginDualMap_hom {M N : LeftDifferentialGradedModule.{u, w} A}
    (f : M ⟶ N) (n : ℤ) :
    (pontryaginDualMap f).hom n = CharacterModule.dual (f.hom (-n)) := rfl

/-- Pontryagin duality is a contravariant functor from left to right differential graded
modules. -/
@[stacks 0FQD "Pontryagin duality functor"]
def pontryaginDualFunctor (A : CochainDGAlgebra.{u, v} R) :
    (LeftDifferentialGradedModule.{u, w} A)ᵒᵖ ⥤
      DifferentialGradedModule.{u, w} A where
  obj M := pontryaginDual M.unop
  map f := pontryaginDualMap f.unop
  map_id := by
    intro X
    apply DifferentialGradedModule.hom_ext
    intro n x
    rfl
  map_comp := by
    intro X Y Z f g
    apply DifferentialGradedModule.hom_ext
    intro n x
    change CharacterModule.dual _ x = _
    rfl

end LeftDifferentialGradedModule

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- Section 22.19 (0FQD): the distinguished Pontryagin-dual right DG module `Aᵛ`. -/
@[stacks 0FQD "dual regular differential graded module"]
def dualRegularModule (A : CochainDGAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v} A :=
  LeftDifferentialGradedModule.pontryaginDual A.leftRegularModule

/-- The degree-`n` component of `Aᵛ` is `Hom_ℤ(A^{-n}, ℚ/ℤ)`. -/
@[simp]
theorem dualRegularModule_X (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    A.dualRegularModule.X n = ModuleCat.of R (CharacterModule (A.X (-n))) := rfl

end CochainDGAlgebra

/-- Reusable notation for the distinguished Pontryagin-dual right DG module. -/
scoped[DifferentialGradedModule] postfix:max "ᵛ" => CochainDGAlgebra.dualRegularModule

open scoped DifferentialGradedModule
