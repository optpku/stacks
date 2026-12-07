module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphism Actions on a Fixed Differential Graded Module

This leaf owns the reusable degreewise form of an action of a cochain differential graded
algebra on a fixed differential graded module.  `ActionOn` is the mathlib-facing specialization
to an actual `CochainComplex`; the raw-family interface is retained for compatibility with
degreewise constructions.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

variable {R : Type u} [CommRing R]

namespace CategoryTheory.CochainComplex

/-- The endomorphism DGA of a cochain complex of `R`-modules, obtained from the canonical
`R`-linear differential graded category of cochain complexes. -/
@[stacks 0FQ3 "endomorphism DGA of a cochain complex"]
def endomorphismDGA (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainDGAlgebra.{u, v} R :=
  @DifferentialGradedCategory.endomorphismDGA R _
    (CochainComplex (ModuleCat.{v} R) ℤ)
    (differentialGradedCategory (ModuleCat.{v} R) R) K

end CategoryTheory.CochainComplex

section

variable {K : CochainComplex (ModuleCat.{v} R) ℤ}

private theorem cochain_comp_castHom {i j k l : ℤ} (f : Cochain K K i) (g : Cochain K K j)
    (h : i + j = k) (e : k = l) :
    @castHom ℤ (fun n : ℤ ↦ Cochain K K n) k l e (Cochain.comp f g h) =
      Cochain.comp f g (h.trans e) := by
  cases e
  rfl

private theorem cochain_v_apply (z : Cochain K K n) (p q : ℤ) (hpq : p + n = q)
    (x : K.X p) :
    (z.v p q hpq).hom x =
      cast (congrArg (fun k : ℤ ↦ (K.X k : Type v)) (show n + p = q by omega))
        ((z.v p (n + p) (Int.add_comm p n)).hom x) := by
  have hq : q = n + p := by omega
  cases hq
  rfl

private theorem castLinearMap_apply {M N N' : ModuleCat.{v} R} (h : N = N')
    (f : M →ₗ[R] N) (x : M) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

private theorem cochain_v_apply_cast (z : Cochain K K n) (p q q' : ℤ)
    (hpq : p + n = q) (hpq' : p + n = q') (x : K.X p) :
    (z.v p q hpq).hom x =
      cast (congrArg (fun k : ℤ ↦ (K.X k : Type v)) (hpq'.symm.trans hpq))
        ((z.v p q' hpq').hom x) := by
  have hq : q = q' := hpq.symm.trans hpq'
  cases hq
  rfl

end

/-- Degreewise data for a morphism from `A` to the endomorphism differential graded algebra of
the fixed differential graded `R`-module `(M, dM)`.  The `d_sq` field records the condition that
`dM` is genuinely a differential; all remaining fields are the unital multiplicative action and
its compatibility with the differential. -/
@[stacks 0FQ3]
structure EndomorphismDGAHom (A : CochainDGAlgebra R)
    (M : ℤ → ModuleCat.{v} R) (dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)) where
  /-- The degree-`m` action of `A^m` on the fixed graded module. -/
  map : ∀ m : ℤ, A.X m →ₗ[R] ∀ p : ℤ, M p →ₗ[R] M (m + p)
  /-- The fixed differential squares to zero. -/
  d_sq (n : ℤ) (x : M n) : dM (n + 1) (dM n x) = 0
  /-- The unit of `A` acts by scalar multiplication. -/
  map_one (r : R) (p : ℤ) (x : M p) :
    map 0 (r • A.one) p x = cast (LeftDifferentialGradedModule.zeroActionTarget p) (r • x)
  /-- Multiplication in `A` acts by composition. -/
  map_mul (i j : ℤ) (a : A.X i) (b : A.X j) (p : ℤ) (x : M p) :
    map (i + j) (A.mul i j a b) p x =
      cast (LeftDifferentialGradedModule.mulActionTarget p i j) (map i a (j + p) (map j b p x))
  /-- The action intertwines the differential on `A` with the endomorphism differential. -/
  comm_d (m : ℤ) (a : A.X m) (p : ℤ) (x : M p) :
    dM (m + p) (map m a p x) =
      cast (LeftDifferentialGradedModule.dLeftActionTarget p m) (map (m + 1) (A.d m a) p x) +
        (m.negOnePow : R) •
          cast (LeftDifferentialGradedModule.dRightActionTarget p m) (map m a (p + 1) (dM p x))

namespace EndomorphismDGAHom

variable {A : CochainDGAlgebra R} {M : ℤ → ModuleCat.{v} R}
  {dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)}

/-- An endomorphism-DGA action evaluates on a homogeneous algebra element and module element. -/
instance : CoeFun (EndomorphismDGAHom A M dM)
    (fun _ ↦ ∀ m : ℤ, A.X m → ∀ p : ℤ, M p → M (m + p)) where
  coe tau := fun m a p x ↦ tau.map m a p x

/-- Coercion to a function is evaluation of the degreewise action. -/
@[simp] theorem coe_apply (tau : EndomorphismDGAHom A M dM)
    (m : ℤ) (a : A.X m) (p : ℤ) (x : M p) :
    tau m a p x = tau.map m a p x := rfl

/-- Endomorphism-DGA actions are determined by their values on homogeneous elements. -/
@[ext] theorem ext {tau₁ tau₂ : EndomorphismDGAHom A M dM}
    (h : ∀ (m : ℤ) (a : A.X m) (p : ℤ) (x : M p), tau₁ m a p x = tau₂ m a p x) :
    tau₁ = tau₂ := by
  cases tau₁ with
  | mk map₁ d₁ one₁ mul₁ comm₁ =>
    cases tau₂ with
    | mk map₂ d₂ one₂ mul₂ comm₂ =>
      simp only [mk.injEq]
      have hm : map₁ = map₂ := by
        funext m
        apply LinearMap.ext
        intro a
        funext p
        apply LinearMap.ext
        intro x
        exact h m a p x
      subst map₂
      rfl

/-- The multiplicativity field, exposed in evaluation form. -/
theorem map_mul_apply (tau : EndomorphismDGAHom A M dM)
    (i j : ℤ) (a : A.X i) (b : A.X j) (p : ℤ) (x : M p) :
    tau (i + j) (A.mul i j a b) p x =
      cast (LeftDifferentialGradedModule.mulActionTarget p i j) (tau i a (j + p) (tau j b p x)) := tau.map_mul i j a b p x

/-- Differential compatibility, exposed in evaluation form. -/
theorem comm_d_apply (tau : EndomorphismDGAHom A M dM)
    (m : ℤ) (a : A.X m) (p : ℤ) (x : M p) :
    dM (m + p) (tau m a p x) =
      cast (LeftDifferentialGradedModule.dLeftActionTarget p m) (tau (m + 1) (A.d m a) p x) +
        (m.negOnePow : R) •
          cast (LeftDifferentialGradedModule.dRightActionTarget p m) (tau m a (p + 1) (dM p x)) := tau.comm_d m a p x

/-- Package an endomorphism-DGA action as a left differential graded module. -/
def toLeftDifferentialGradedModule (tau : EndomorphismDGAHom A M dM) :
    LeftDifferentialGradedModule A where
  X := M
  d := dM
  smul n m :=
    { toFun := fun a ↦ tau.map n a m
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro x
        exact congrArg (fun f ↦ f m x) ((tau.map n).map_add a b)
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro x
        exact congrArg (fun f ↦ f m x) ((tau.map n).map_smul r a) }
  d_sq := tau.d_sq
  smul_one := tau.map_one
  smul_mul := fun i j p a b x ↦ tau.map_mul i j a b p x
  comm_d := fun i p a x ↦ tau.comm_d i a p x

/-- The module packaged from an action has the prescribed graded pieces. -/
@[simp] theorem toLeftDifferentialGradedModule_X (tau : EndomorphismDGAHom A M dM) (n : ℤ) :
    tau.toLeftDifferentialGradedModule.X n = M n := rfl

/-- The module packaged from an action has the prescribed differential. -/
@[simp] theorem toLeftDifferentialGradedModule_d (tau : EndomorphismDGAHom A M dM) (n : ℤ) :
    tau.toLeftDifferentialGradedModule.d n = dM n := rfl

/-- The module packaged from an action uses the given degreewise action. -/
@[simp] theorem toLeftDifferentialGradedModule_smul (tau : EndomorphismDGAHom A M dM)
    (n m : ℤ) (a : A.X n) (x : M m) :
    tau.toLeftDifferentialGradedModule.smul n m a x = tau n a m x := rfl

end EndomorphismDGAHom

namespace LeftDifferentialGradedModule

/-- A genuine DGA morphism from `A` to the endomorphism DGA of the cochain complex `K`.  This is
the preferred library-facing interface for an action on an already bundled complex. -/
@[stacks 0FQ3 "differential graded action on a cochain complex"]
abbrev ActionOn (A : CochainDGAlgebra.{u, v} R)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :=
  CochainDGAlgebra.Hom A (CochainComplex.endomorphismDGA K)

namespace ActionOn

variable {A : CochainDGAlgebra.{u, v} R}
  {K : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Evaluating a genuine map to the endomorphism DGA gives its homogeneous action value. -/
def toEndomorphismValue (tau : ActionOn A K)
    (n : ℤ) (a : A.X n) (p : ℤ) (x : K.X p) : K.X (n + p) :=
  (((tau.toCochainMap.f n a : CochainComplex.HomComplex.Cochain K K n).v
      p (n + p) (Int.add_comm p n)).hom) x

private theorem toEndomorphismValue_eq (tau : ActionOn A K)
    (n : ℤ) (a : A.X n) (p : ℤ) (x : K.X p) :
    toEndomorphismValue tau n a p x =
      (((tau.map n a : Cochain K K n).v p (n + p) (Int.add_comm p n)).hom) x := rfl

/-- Forget a genuine map to the endomorphism DGA to its degreewise action data. -/
def toEndomorphismDGAHom (tau : ActionOn A K) :
    EndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom) where
  map n :=
    { toFun := fun a p ↦
        { toFun := toEndomorphismValue tau n a p
          map_add' := by
            intro x y
            simp [toEndomorphismValue]
          map_smul' := by
            intro r x
            simp [toEndomorphismValue] }
      map_add' := by
        intro a b
        funext p
        apply LinearMap.ext
        intro x
        change (((tau.map n (a + b) : CochainComplex.HomComplex.Cochain K K n).v
          p (n + p) (Int.add_comm p n)).hom) x = _
        rw [(tau.map n).map_add a b]
        rfl
      map_smul' := by
        intro r a
        funext p
        apply LinearMap.ext
        intro x
        change (((tau.map n (r • a) : CochainComplex.HomComplex.Cochain K K n).v
          p (n + p) (Int.add_comm p n)).hom) x = _
        rw [(tau.map n).map_smul r a]
        rfl }
  d_sq := by
    intro n x
    change ((K.d n (n + 1) ≫ K.d (n + 1) ((n + 1) + 1)).hom) x = 0
    rw [K.d_comp_d]
    rfl
  map_one := by
    intro r p x
    unfold LeftDifferentialGradedModule.ActionOn.toEndomorphismValue
    change (((tau.map 0 (r • A.one) : Cochain K K 0).v p (0 + p) (Int.add_comm p 0)).hom) x = _
    rw [(tau.map 0).map_smul, tau.map_one]
    change r • (((Cochain.ofHom (𝟙 K)).v p (0 + p) (Int.add_comm p 0)).hom x) = _
    rw [cochain_v_apply_cast (Cochain.ofHom (𝟙 K)) p (0 + p) p _ (add_zero p) x]
    simp only [Cochain.ofHom_v, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    have h := (ModuleCat.castLinearMap (congrArg K.X (zero_add p).symm)
      (LinearMap.id : K.X p →ₗ[R] K.X p)).map_smul r x
    rw [castLinearMap_apply, castLinearMap_apply] at h
    exact h.symm
  map_mul := by
    intro i j a b p x
    change (((tau.map (i + j) (A.mul i j a b) : Cochain K K (i + j)).v
      p ((i + j) + p) (Int.add_comm p (i + j))).hom) x = _
    rw [tau.map_mul]
    change (((castHom (Int.add_comm j i)
      (Cochain.comp (tau.map j b) (tau.map i a) rfl) : Cochain K K (i + j)).v
        p ((i + j) + p) (Int.add_comm p (i + j))).hom) x = _
    rw [cochain_comp_castHom, Cochain.comp_v _ _ _ p (j + p) ((i + j) + p)
      (Int.add_comm p j) (by omega)]
    exact cochain_v_apply (tau.map i a) (j + p) ((i + j) + p) _ _
  comm_d := by
    intro n a p x
    change (K.d (n + p) ((n + p) + 1)).hom (toEndomorphismValue tau n a p x) =
      cast (LeftDifferentialGradedModule.dLeftActionTarget p n)
          (toEndomorphismValue tau (n + 1) (A.d n a) p x) +
        (n.negOnePow : R) • cast (LeftDifferentialGradedModule.dRightActionTarget p n)
          (toEndomorphismValue tau n a (p + 1) ((K.d p (p + 1)).hom x))
    letI := CochainComplex.differentialGradedCategory (ModuleCat.{v} R) R
    have ht := tau.comm_d n (n + 1) (by simp [ComplexShape.up_Rel])
    dsimp only [CochainComplex.endomorphismDGA, DifferentialGradedCategory.endomorphismDGA] at ht
    rw [DifferentialGradedCategory.homComplex_d] at ht
    have h := congrArg (fun f : A.X n →ₗ[R] Cochain K K (n + 1) ↦
      (((f a).v p ((n + p) + 1) (by omega)).hom) x) ht
    change ((δ n (n + 1) (tau.map n a)).v p ((n + p) + 1) (by omega)).hom x =
      ((tau.map (n + 1) (A.d n a)).v p ((n + p) + 1) (by omega)).hom x at h
    rw [δ_v n (n + 1) rfl _ p ((n + p) + 1) _ (n + p) (p + 1) (by omega) rfl] at h
    change (K.d (n + p) ((n + p) + 1)).hom (tau.toEndomorphismValue n a p x) +
      ((n + 1).negOnePow : ℤ) •
        ((tau.map n a).v (p + 1) ((n + p) + 1) (by omega)).hom
          ((K.d p (p + 1)).hom x) =
      ((tau.map (n + 1) (A.d n a)).v p ((n + p) + 1) (by omega)).hom x at h
    rw [cochain_v_apply (tau.map n a) (p + 1),
      cochain_v_apply (tau.map (n + 1) (A.d n a)) p,
      Int.negOnePow_succ, Units.val_neg, neg_smul, ← sub_eq_add_neg] at h
    simpa only [toEndomorphismValue_eq, Int.cast_smul_eq_zsmul] using
      (sub_eq_iff_eq_add.mp h)

/-- The degreewise action underlying a genuine endomorphism-DGA morphism is evaluation of its
homogeneous cochain. -/
@[simp] theorem toEndomorphismDGAHom_apply (tau : ActionOn A K)
    (n : ℤ) (a : A.X n) (p : ℤ) (x : K.X p) :
    tau.toEndomorphismDGAHom n a p x = toEndomorphismValue tau n a p x := rfl

end ActionOn

end LeftDifferentialGradedModule

namespace EndomorphismDGAHom

variable {A : CochainDGAlgebra.{u, v} R}
  {K : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Degree equality used to turn a degreewise action map into a homogeneous endomorphism
cochain. -/
theorem actionCochainTargetEq (n p q : ℤ) (hpq : p + n = q) : n + p = q := by
  calc
    n + p = p + n := add_comm _ _
    _ = q := hpq

private theorem castLinearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) : ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N') (r : R)
    (f : M →ₗ[R] N) : ModuleCat.castLinearMap h (r • f) =
      r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

/-- The homogeneous endomorphism cochain determined by degreewise action data. -/
def toActionCochain
    (tau : EndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom))
    (n : ℤ) (a : A.X n) : CochainComplex.HomComplex.Cochain K K n :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    ModuleCat.ofHom <| ModuleCat.castLinearMap
      (congrArg K.X (actionCochainTargetEq n p q hpq)) (tau.map n a p)

/-- Package degreewise endomorphism action data as a genuine DGA morphism to the endomorphism
DGA of `K`. -/
def toActionOn
    (tau : EndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom)) :
    LeftDifferentialGradedModule.ActionOn A K where
  map n :=
    { toFun := toActionCochain tau n
      map_add' := by
        intro a b
        apply CochainComplex.HomComplex.Cochain.ext
        intro p q hpq
        dsimp [toActionCochain]
        rw [(tau.map n).map_add a b]
        change ModuleCat.ofHom (ModuleCat.castLinearMap _ (tau.map n a p + tau.map n b p)) = _
        rw [castLinearMap_add]
        rfl
      map_smul' := by
        intro r a
        apply CochainComplex.HomComplex.Cochain.ext
        intro p q hpq
        dsimp [toActionCochain]
        rw [(tau.map n).map_smul r a]
        change ModuleCat.ofHom (ModuleCat.castLinearMap _ (r • tau.map n a p)) = _
        rw [castLinearMap_smul]
        rfl }
  comm_d := by
    intro i j hij
    have hj : i + 1 = j := by simpa only [ComplexShape.up_Rel] using hij
    cases hj
    letI := CochainComplex.differentialGradedCategory (ModuleCat.{v} R) R
    apply LinearMap.ext
    intro a
    change ((CochainComplex.endomorphismDGA K).toCochainComplex.d i (i + 1)).hom
        (toActionCochain tau i a) = toActionCochain tau (i + 1) (A.d i a)
    dsimp only [CochainComplex.endomorphismDGA, DifferentialGradedCategory.endomorphismDGA]
    rw [DifferentialGradedCategory.homComplex_d]
    change δ i (i + 1) (toActionCochain tau i a) =
      toActionCochain tau (i + 1) (A.d i a)
    apply Cochain.ext
    intro p q hpq
    have hq : q = (i + p) + 1 := by omega
    cases hq
    rw [δ_v i (i + 1) rfl _ p ((i + p) + 1) hpq (i + p) (p + 1) (by omega) rfl]
    ext x
    change (K.d (i + p) ((i + p) + 1)).hom (tau.map i a p x) +
      ((i + 1).negOnePow : ℤ) • ModuleCat.castLinearMap _ (tau.map i a (p + 1))
        ((K.d p (p + 1)).hom x) =
      ModuleCat.castLinearMap _ (tau.map (i + 1) (A.d i a) p) x
    rw [castLinearMap_apply, castLinearMap_apply, tau.comm_d i a p x,
      Int.negOnePow_succ, Units.val_neg, neg_smul]
    simp only [← Int.cast_smul_eq_zsmul R]
    abel
  map_one := by
    apply Cochain.ext₀
    intro p
    ext x
    change ModuleCat.castLinearMap _ (tau.map 0 A.one p) x = x
    have h := tau.map_one (1 : R) p x
    simp only [one_smul] at h
    rw [castLinearMap_apply, h, cast_cast]
    rfl
  map_mul := by
    intro i j a b
    apply Cochain.ext
    intro p q hpq
    have hq : q = (i + j) + p := by omega
    cases hq
    change ModuleCat.ofHom (tau.map (i + j) (A.mul i j a b) p) =
      (castHom (Int.add_comm j i)
        (Cochain.comp (EndomorphismDGAHom.toActionCochain tau j b)
          (EndomorphismDGAHom.toActionCochain tau i a) rfl) : Cochain K K (i + j)).v
            p ((i + j) + p) _
    rw [cochain_comp_castHom, Cochain.comp_v _ _ _ p (j + p) ((i + j) + p)
      (Int.add_comm p j) (by omega)]
    ext x
    change tau.map (i + j) (A.mul i j a b) p x =
      ModuleCat.castLinearMap _ (tau.map i a (j + p)) (tau.map j b p x)
    rw [tau.map_mul, castLinearMap_apply]

/-- Evaluating the packaged genuine DGA morphism recovers the associated homogeneous cochain. -/
@[simp] theorem toActionOn_apply
    (tau : EndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom))
    (n : ℤ) (a : A.X n) :
    toActionOn tau n a = toActionCochain tau n a := rfl

/-- Degreewise action data on a cochain complex is equivalent to a genuine DGA morphism into its
endomorphism DGA. -/
def equivActionOn (A : CochainDGAlgebra.{u, v} R)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    EndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom) ≃
      LeftDifferentialGradedModule.ActionOn A K where
  toFun := toActionOn
  invFun := LeftDifferentialGradedModule.ActionOn.toEndomorphismDGAHom
  left_inv := by
    intro tau
    apply EndomorphismDGAHom.ext
    intro n a p x
    rfl
  right_inv := by
    intro tau
    have hmap : (toActionOn
        (LeftDifferentialGradedModule.ActionOn.toEndomorphismDGAHom tau)).map = tau.map := by
      funext n
      apply LinearMap.ext
      intro a
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      have hq : q = n + p := by omega
      cases hq
      rfl
    generalize toActionOn
      (LeftDifferentialGradedModule.ActionOn.toEndomorphismDGAHom tau) = sigma at *
    cases sigma
    cases tau
    cases hmap
    rfl

end EndomorphismDGAHom

namespace LeftDifferentialGradedModule

/-- A left differential graded `A`-module whose graded pieces and differential are the fixed pair
`(M, dM)`.  This compatibility fiber supports degreewise constructions that have not yet bundled
their underlying data as a `CochainComplex`. -/
structure WithFixedUnderlying (A : CochainDGAlgebra R) (M : ℤ → ModuleCat.{v} R)
    (dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)) where
  /-- The underlying left differential graded module. -/
  toLeftDifferentialGradedModule : LeftDifferentialGradedModule A
  /-- Its graded pieces are the fixed family `M`. -/
  X_eq : toLeftDifferentialGradedModule.X = M
  /-- Its differential is `dM` after transport along `X_eq`. -/
  d_eq : X_eq ▸ toLeftDifferentialGradedModule.d = dM

namespace WithFixedUnderlying

variable {A : CochainDGAlgebra R} {M : ℤ → ModuleCat.{v} R}
  {dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)}

/-- The fixed-underlying fiber coerces to its underlying left differential graded module. -/
instance : CoeOut (WithFixedUnderlying A M dM) (LeftDifferentialGradedModule A) where
  coe N := N.toLeftDifferentialGradedModule

/-- The left action of a fixed-underlying module, transported to the fixed graded pieces. -/
def smul (N : WithFixedUnderlying A M dM) (n m : ℤ) :
    A.X n →ₗ[R] M m →ₗ[R] M (n + m) :=
  N.X_eq ▸ N.toLeftDifferentialGradedModule.smul n m

/-- A fixed-underlying module evaluates on homogeneous algebra and module elements. -/
instance : CoeFun (WithFixedUnderlying A M dM)
    (fun _ ↦ ∀ n m : ℤ, A.X n → M m → M (n + m)) where
  coe N := fun n m a x ↦ N.smul n m a x

/-- Coercion to a function is evaluation of the transported action. -/
@[simp] theorem coe_apply (N : WithFixedUnderlying A M dM)
    (n m : ℤ) (a : A.X n) (x : M m) : N n m a x = N.smul n m a x := rfl

/-- Curry the action of a fixed-underlying module into endomorphism-DGA action data. -/
def toEndomorphismDGAHom (N : WithFixedUnderlying A M dM) :
    EndomorphismDGAHom A M dM where
  map n :=
    { toFun := fun a m ↦ N.smul n m a
      map_add' := by
        intro a b
        funext m
        apply LinearMap.ext
        intro x
        exact congrArg (fun f ↦ f x) ((N.smul n m).map_add a b)
      map_smul' := by
        intro r a
        funext m
        apply LinearMap.ext
        intro x
        exact congrArg (fun f ↦ f x) ((N.smul n m).map_smul r a) }
  d_sq := by
    rcases N with ⟨L, hX, hd⟩
    cases hX
    cases hd
    exact L.d_sq
  map_one := by
    rcases N with ⟨L, hX, hd⟩
    cases hX
    cases hd
    exact L.smul_one
  map_mul := by
    rcases N with ⟨L, hX, hd⟩
    cases hX
    cases hd
    exact fun i j a b p x ↦ L.smul_mul i j p a b x
  comm_d := by
    rcases N with ⟨L, hX, hd⟩
    cases hX
    cases hd
    exact fun i a p x ↦ L.comm_d i p a x

/-- Recovering action data from a fixed-underlying module evaluates by its transported action. -/
@[simp] theorem toEndomorphismDGAHom_apply (N : WithFixedUnderlying A M dM)
    (n : ℤ) (a : A.X n) (m : ℤ) (x : M m) :
    N.toEndomorphismDGAHom n a m x = N n m a x := rfl

/-- Package endomorphism-DGA action data in the fixed-underlying fiber. -/
def ofEndomorphismDGAHom (tau : EndomorphismDGAHom A M dM) :
    WithFixedUnderlying A M dM :=
  ⟨tau.toLeftDifferentialGradedModule, rfl, rfl⟩

/-- Packaging action data and evaluating recovers its original action. -/
@[simp] theorem ofEndomorphismDGAHom_apply (tau : EndomorphismDGAHom A M dM)
    (n m : ℤ) (a : A.X n) (x : M m) :
    ofEndomorphismDGAHom tau n m a x = tau n a m x := rfl

/-- Packaging endomorphism action data and currying again is the identity. -/
@[simp] theorem toEndomorphismDGAHom_ofEndomorphismDGAHom
    (tau : EndomorphismDGAHom A M dM) :
    (ofEndomorphismDGAHom tau).toEndomorphismDGAHom = tau := by
  apply EndomorphismDGAHom.ext (h := ?_)
  intro n a m x
  exact ofEndomorphismDGAHom_apply tau n m a x

/-- Currying a fixed-underlying module action and packaging it again is the identity. -/
@[simp] theorem ofEndomorphismDGAHom_toEndomorphismDGAHom
    (N : WithFixedUnderlying A M dM) :
    ofEndomorphismDGAHom N.toEndomorphismDGAHom = N := by
  cases N with
  | mk L hX hd =>
    cases hX
    cases hd
    cases L
    rfl

/-- Fixed-underlying left differential graded module structures are equivalent to their
degreewise homogeneous action data. -/
def equivEndomorphismDGAHom (A : CochainDGAlgebra R) (M : ℤ → ModuleCat.{v} R)
    (dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)) :
    WithFixedUnderlying A M dM ≃ EndomorphismDGAHom A M dM where
  toFun := toEndomorphismDGAHom
  invFun := ofEndomorphismDGAHom
  left_inv := ofEndomorphismDGAHom_toEndomorphismDGAHom
  right_inv := toEndomorphismDGAHom_ofEndomorphismDGAHom

/-- Lemma 22.13.1: left differential graded `A`-module structures on a fixed cochain complex `K`
are equivalent to genuine DGA morphisms from `A` to the endomorphism DGA of `K`. -/
@[stacks 0FQ3]
def equivActionOn (A : CochainDGAlgebra.{u, v} R)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    WithFixedUnderlying A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom) ≃
      LeftDifferentialGradedModule.ActionOn A K :=
  (equivEndomorphismDGAHom A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom)).trans
    (EndomorphismDGAHom.equivActionOn A K)

/-- The canonical fixed-complex equivalence sends a module structure to its genuine
endomorphism-DGA morphism. -/
@[simp] theorem equivActionOn_apply
    {A : CochainDGAlgebra.{u, v} R} {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (N : WithFixedUnderlying A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom)) :
    equivActionOn A K N = N.toEndomorphismDGAHom.toActionOn := rfl

/-- The forward map of the fixed-underlying equivalence curries the module action. -/
@[simp] theorem equivEndomorphismDGAHom_apply (N : WithFixedUnderlying A M dM) :
    equivEndomorphismDGAHom A M dM N = N.toEndomorphismDGAHom := rfl

/-- The inverse map of the fixed-underlying equivalence packages endomorphism action data. -/
@[simp] theorem equivEndomorphismDGAHom_symm_apply (tau : EndomorphismDGAHom A M dM) :
    (equivEndomorphismDGAHom A M dM).symm tau = ofEndomorphismDGAHom tau := rfl

/-- Currying fixed-underlying module actions is injective. -/
theorem toEndomorphismDGAHom_injective :
    Function.Injective
      (fun N : WithFixedUnderlying A M dM ↦ N.toEndomorphismDGAHom) := by
  intro N₁ N₂ h
  simpa only [ofEndomorphismDGAHom_toEndomorphismDGAHom] using
    congrArg ofEndomorphismDGAHom h

/-- Fixed-underlying modules are determined by their homogeneous actions. -/
@[ext] theorem ext {N₁ N₂ : WithFixedUnderlying A M dM}
    (h : ∀ (n m : ℤ) (a : A.X n) (x : M m), N₁ n m a x = N₂ n m a x) :
    N₁ = N₂ := by
  apply toEndomorphismDGAHom_injective
  apply EndomorphismDGAHom.ext
  intro n a m x
  exact h n m a x

/-- Currying fixed-underlying module actions is bijective. -/
theorem toEndomorphismDGAHom_bijective :
    Function.Bijective
      (fun N : WithFixedUnderlying A M dM ↦ N.toEndomorphismDGAHom) := by
  refine ⟨toEndomorphismDGAHom_injective, ?_⟩
  intro tau
  refine ⟨ofEndomorphismDGAHom tau, ?_⟩
  exact toEndomorphismDGAHom_ofEndomorphismDGAHom tau

end WithFixedUnderlying

/-- Recover the fixed-underlying left differential graded module from its genuine
endomorphism-DGA action on a bundled cochain complex. -/
def ActionOn.toFixed
    {A : CochainDGAlgebra.{u, v} R} {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (rho : ActionOn A K) :
    WithFixedUnderlying A (fun n ↦ K.X n) (fun n ↦ (K.d n (n + 1)).hom) :=
  (WithFixedUnderlying.equivActionOn A K).symm rho

end LeftDifferentialGradedModule
