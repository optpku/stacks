module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Complex

/-!
# The Regular Module as a Tensor Unit

This file constructs the canonical isomorphism `A ⊗_A N ≅ N` for a left differential graded
`A`-module.  Both directions are explicit: multiplication evaluates a balanced tensor, while
the inverse sends `x` to `1 ⊗ x`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape
open HomologicalComplex

namespace DifferentialGradedModule.TensorProduct

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

private theorem regularApply_cast {I : Type*} {F G : I → Type v}
    (f : ∀ i, F i → G i) {i j : I} (h : i = j) (z : F i) :
    f j (cast (congrArg F h) z) = cast (congrArg G h) (f i z) := by
  subst j
  rfl

private theorem regularCast_zero (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j) :
    cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) (0 : X i) = 0 := by
  subst j
  rfl

private theorem regularCast_add (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (x y : X i) :
    cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) (x + y) =
      cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) x +
        cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) y := by
  subst j
  rfl

private theorem regularCast_smul (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (r : R) (x : X i) :
    cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) (r • x) =
      r • cast (congrArg (fun t : ℤ ↦ (X t : Type v)) h) x := by
  subst j
  rfl

/-- Evaluate two homogeneous inputs by the left module action and transport to the specified
total degree. -/
def regularEvaluationValue (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (a : A.X p) (x : N.X q) : N.X n :=
  cast (congrArg (fun i : ℤ ↦ (N.X i : Type v)) h) (N.smul p q a x)

/-- Regular evaluation is additive in its algebra input. -/
theorem regularEvaluationValue_add_left (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (a b : A.X p) (x : N.X q) :
    regularEvaluationValue N n p q h (a + b) x =
      regularEvaluationValue N n p q h a x + regularEvaluationValue N n p q h b x := by
  subst n
  exact LinearMap.congr_fun ((N.smul p q).map_add a b) x

/-- Regular evaluation is `R`-linear in its algebra input. -/
theorem regularEvaluationValue_smul_left (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (r : R) (a : A.X p) (x : N.X q) :
    regularEvaluationValue N n p q h (r • a) x =
      r • regularEvaluationValue N n p q h a x := by
  subst n
  exact LinearMap.congr_fun ((N.smul p q).map_smul r a) x

/-- Regular evaluation is additive in its module input. -/
theorem regularEvaluationValue_add_right (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (a : A.X p) (x y : N.X q) :
    regularEvaluationValue N n p q h a (x + y) =
      regularEvaluationValue N n p q h a x + regularEvaluationValue N n p q h a y := by
  subst n
  exact (N.smul p q a).map_add x y

/-- Regular evaluation is `R`-linear in its module input. -/
theorem regularEvaluationValue_smul_right (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (r : R) (a : A.X p) (x : N.X q) :
    regularEvaluationValue N n p q h a (r • x) =
      r • regularEvaluationValue N n p q h a x := by
  subst n
  exact (N.smul p q a).map_smul r x

/-- Evaluation of one homogeneous tensor summand by the left module action. -/
def regularEvaluationComponent (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) :
    baseTensor (R := R) (A.regularModule.X p) (N.X q) ⟶ N.X n :=
  ModuleCat.TensorProduct.lift R <| LinearMap.mk₂ R
    (regularEvaluationValue N n p q h)
    (regularEvaluationValue_add_left N n p q h)
    (regularEvaluationValue_smul_left N n p q h)
    (regularEvaluationValue_add_right N n p q h)
    (regularEvaluationValue_smul_right N n p q h)

/-- Evaluation on the unbalanced total tensor term. -/
def regularEvaluationDesc (N : LeftDifferentialGradedModule.{u, v} A) (n : ℤ) :
    rawTerm A.regularModule N n ⟶ N.X n :=
  mapBifunctorDesc (K₁ := rightComplex A.regularModule) (K₂ := leftComplex N)
    (F := baseBifunctor (R := R)) (c := up ℤ)
    (fun p q h ↦ regularEvaluationComponent N n p q h)

/-- The linear evaluation map before passing to the balancing quotient. -/
def regularEvaluationRaw (N : LeftDifferentialGradedModule.{u, v} A) (n : ℤ) :
    rawTerm A.regularModule N n →ₗ[R] N.X n :=
  (regularEvaluationDesc N n).hom

private theorem regularEvaluationRaw_ι_tmul (N : LeftDifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (a : A.X p) (x : N.X q) :
    regularEvaluationRaw N n
        ((ιMapBifunctor (rightComplex A.regularModule) (leftComplex N)
          (baseBifunctor (R := R)) (up ℤ) p q n h).hom (a ⊗ₜ[R] x)) =
      regularEvaluationValue N n p q h a x := by
  exact congrArg
    (fun f : baseTensor (R := R) (A.regularModule.X p) (N.X q) ⟶ N.X n ↦
      f (a ⊗ₜ[R] x))
    (ι_mapBifunctorDesc
      (K₁ := rightComplex A.regularModule) (K₂ := leftComplex N)
      (F := baseBifunctor (R := R)) (c := up ℤ)
      (fun p q h ↦ regularEvaluationComponent N n p q h) p q h)

/-- Evaluation kills the homogeneous balancing relations. -/
theorem regularEvaluation_relations (N : LeftDifferentialGradedModule.{u, v} A) (n : ℤ) :
    relations A.regularModule N n ≤ LinearMap.ker (regularEvaluationRaw N n) := by
  apply Submodule.span_le.mpr
  rintro z ⟨p, i, q, h, a, b, x, rfl⟩
  change regularEvaluationRaw N n (balanceGenerator A.regularModule N p i q n h a b x) = 0
  rw [balanceGenerator, map_sub, regularEvaluationRaw_ι_tmul, regularEvaluationRaw_ι_tmul]
  unfold regularEvaluationValue
  change cast (congrArg (fun t : ℤ ↦ (N.X t : Type v)) h)
      (N.smul (p + i) q (A.mul p i a b) x) - _ = 0
  rw [N.smul_mul]
  simp only [cast_cast]
  exact sub_self _

/-- Evaluation descended to the relative tensor quotient in one degree. -/
def regularEvaluationLinear (N : LeftDifferentialGradedModule.{u, v} A) (n : ℤ) :
    family A.regularModule N n →ₗ[R] N.X n :=
  (relations A.regularModule N n).liftQ
    (regularEvaluationRaw N n) (regularEvaluation_relations N n)

private theorem regularEvaluationLinear_tmul (N : LeftDifferentialGradedModule.{u, v} A)
    (p q : ℤ) (a : A.X p) (x : N.X q) :
    regularEvaluationLinear N (p + q) (tmul A.regularModule N a x) =
      N.smul p q a x := by
  change regularEvaluationRaw N (p + q)
    ((ιMapBifunctor (rightComplex A.regularModule) (leftComplex N)
      (baseBifunctor (R := R)) (up ℤ) p q (p + q) rfl).hom (a ⊗ₜ[R] x)) = _
  exact regularEvaluationRaw_ι_tmul N (p + q) p q rfl a x

/-- Degreewise regular evaluation commutes with the cochain differentials. -/
theorem regularEvaluation_comm (N : LeftDifferentialGradedModule.{u, v} A)
    (i j : ℤ) (hij : (up ℤ).Rel i j) :
    ModuleCat.ofHom (regularEvaluationLinear N i) ≫ N.toCochainComplex.d i j =
      (complex A.regularModule N).d i j ≫
        ModuleCat.ofHom (regularEvaluationLinear N j) := by
  have hj : i + 1 = j := hij
  subst j
  have hd : N.toCochainComplex.d i (i + 1) = ModuleCat.ofHom (N.d i) :=
    CochainComplex.of_d N.X (fun n ↦ ModuleCat.ofHom (N.d n)) i
  rw [hd]
  apply family_hom_ext A.regularModule N
  intro p q hpq a x
  subst i
  change N.d (p + q)
      (regularEvaluationLinear N (p + q) (tmul A.regularModule N a x)) =
    regularEvaluationLinear N ((p + q) + 1)
      ((complex A.regularModule N).d (p + q) ((p + q) + 1)
        (tmul A.regularModule N a x))
  rw [regularEvaluationLinear_tmul, differential_tmul, map_add, map_smul,
    regularApply_cast (fun n z ↦ regularEvaluationLinear N n z) (differentialLeftDegree p q),
    regularApply_cast (fun n z ↦ regularEvaluationLinear N n z) (differentialRightDegree p q),
    regularEvaluationLinear_tmul, regularEvaluationLinear_tmul]
  exact N.comm_d p q a x
/-- The cochain map `A ⊗_A N ⟶ N` induced by the left `A`-action. -/
def regularEvaluation (N : LeftDifferentialGradedModule.{u, v} A) :
    complex A.regularModule N ⟶ N.toCochainComplex where
  f n := ModuleCat.ofHom (regularEvaluationLinear N n)
  comm' := regularEvaluation_comm N

/-- The value of coevaluation is the pure tensor `1 ⊗ x`, reindexed from degree `0 + n`. -/
def regularCoevaluationValue (N : LeftDifferentialGradedModule.{u, v} A)
    (n : ℤ) (x : N.X n) : family A.regularModule N n :=
  cast (congrArg (fun i : ℤ ↦ (family A.regularModule N i : Type v)) (zero_add n))
    (tmul A.regularModule N A.one x)

/-- Regular coevaluation preserves addition. -/
theorem regularCoevaluationValue_add (N : LeftDifferentialGradedModule.{u, v} A)
    (n : ℤ) (x y : N.X n) :
    regularCoevaluationValue N n (x + y) =
      regularCoevaluationValue N n x + regularCoevaluationValue N n y := by
  unfold regularCoevaluationValue
  rw [show tmul A.regularModule N A.one (x + y) = _ from
    (tmulRight A.regularModule N A.one).map_add x y]
  exact regularCast_add (family A.regularModule N) (zero_add n) _ _

/-- Regular coevaluation preserves `R`-scalar multiplication. -/
theorem regularCoevaluationValue_smul (N : LeftDifferentialGradedModule.{u, v} A)
    (n : ℤ) (r : R) (x : N.X n) :
    regularCoevaluationValue N n (r • x) = r • regularCoevaluationValue N n x := by
  unfold regularCoevaluationValue
  rw [show tmul A.regularModule N A.one (r • x) = _ from
    (tmulRight A.regularModule N A.one).map_smul r x]
  exact regularCast_smul (family A.regularModule N) (zero_add n) r _

/-- Insert the unit as the degree-zero first tensor factor. -/
def regularCoevaluationLinear (N : LeftDifferentialGradedModule.{u, v} A) (n : ℤ) :
    N.X n →ₗ[R] family A.regularModule N n where
  toFun := regularCoevaluationValue N n
  map_add' := regularCoevaluationValue_add N n
  map_smul' := regularCoevaluationValue_smul N n

/-- Degreewise regular coevaluation commutes with the cochain differentials. -/
theorem regularCoevaluation_comm (N : LeftDifferentialGradedModule.{u, v} A)
    (i j : ℤ) (hij : (up ℤ).Rel i j) :
    ModuleCat.ofHom (regularCoevaluationLinear N i) ≫
        (complex A.regularModule N).d i j =
      N.toCochainComplex.d i j ≫ ModuleCat.ofHom (regularCoevaluationLinear N j) := by
  have hj : i + 1 = j := hij
  subst j
  have hd : N.toCochainComplex.d i (i + 1) = ModuleCat.ofHom (N.d i) :=
    CochainComplex.of_d N.X (fun n ↦ ModuleCat.ofHom (N.d n)) i
  rw [hd]
  apply ModuleCat.hom_ext
  ext x
  change (complex A.regularModule N).d i (i + 1) (regularCoevaluationValue N i x) =
    regularCoevaluationValue N (i + 1) (N.d i x)
  unfold regularCoevaluationValue
  erw [regularApply_cast (fun n z ↦ (complex A.regularModule N).d n (n + 1) z)
    (zero_add i), differential_tmul]
  have hz : A.regularModule.d 0 A.one = 0 := A.d_one_eq_zero
  erw [hz, show tmul A.regularModule N (0 : A.regularModule.X 1) x = 0 from
    (tmulLeft A.regularModule N x).map_zero,
    regularCast_zero]
  all_goals try omega
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, zero_add]
  erw [cast_cast]
  rfl

/-- The cochain map `N ⟶ A ⊗_A N` sending `x` to `1 ⊗ x`. -/
def regularCoevaluation (N : LeftDifferentialGradedModule.{u, v} A) :
    N.toCochainComplex ⟶ complex A.regularModule N where
  f n := ModuleCat.ofHom (regularCoevaluationLinear N n)
  comm' := regularCoevaluation_comm N

/-- Evaluation followed by coevaluation is the identity of the relative tensor complex. -/
theorem regularEvaluation_comp_coevaluation (N : LeftDifferentialGradedModule.{u, v} A) :
    regularEvaluation N ≫ regularCoevaluation N = 𝟙 (complex A.regularModule N) := by
  apply hom_ext A.regularModule N
  intro p q a x
  change regularCoevaluationValue N (p + q)
    (regularEvaluationLinear N (p + q) (tmul A.regularModule N a x)) = tmul A.regularModule N a x
  rw [regularEvaluationLinear_tmul]
  have h := congrArg
    (cast (congrArg (fun n : ℤ ↦ (family A.regularModule N n : Type v))
      (congrArg (fun n : ℤ ↦ n + q) (zero_add p))))
    (tmul_smul A.regularModule N 0 p q A.one a x)
  change cast (congrArg (fun n : ℤ ↦ (family A.regularModule N (n + q) : Type v))
      (zero_add p)) (tmul A.regularModule N (A.mul 0 p A.one a) x) = _ at h
  rw [← regularApply_cast (fun n (a : A.X n) ↦ tmul A.regularModule N a x)
    (zero_add p), A.one_mul] at h
  simpa only [regularCoevaluationValue, cast_cast, cast_eq] using h.symm
/-- Coevaluation followed by evaluation is the identity of the left module complex. -/
theorem regularCoevaluation_comp_evaluation (N : LeftDifferentialGradedModule.{u, v} A) :
    regularCoevaluation N ≫ regularEvaluation N = 𝟙 N.toCochainComplex := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  ext x
  change regularEvaluationLinear N n (regularCoevaluationValue N n x) = x
  rw [regularCoevaluationValue,
    regularApply_cast (fun n z ↦ regularEvaluationLinear N n z) (zero_add n),
    regularEvaluationLinear_tmul]
  have h := N.smul_one 1 n x
  simp only [one_smul] at h
  rw [h, cast_cast]
  rfl
/-- Section 22.12 (09LL): the regular right DG module is the left unit for relative tensor
product. -/
@[stacks 09LL "regular differential graded module is a relative tensor unit"]
def regularTensorIso (N : LeftDifferentialGradedModule.{u, v} A) :
    complex A.regularModule N ≅ N.toCochainComplex where
  hom := regularEvaluation N
  inv := regularCoevaluation N
  hom_inv_id := regularEvaluation_comp_coevaluation N
  inv_hom_id := regularCoevaluation_comp_evaluation N

/-- The tensor-unit isomorphism evaluates a homogeneous pure tensor by the left action. -/
theorem regularTensorIso_hom_tmul (N : LeftDifferentialGradedModule.{u, v} A)
    (p q : ℤ) (a : A.X p) (x : N.X q) :
    ModuleCat.Hom.hom ((regularTensorIso N).hom.f (p + q))
        (tmul A.regularModule N a x) =
      N.smul p q a x := by
  exact regularEvaluationLinear_tmul N p q a x

/-- The inverse tensor-unit isomorphism sends an element to the pure tensor `1 ⊗ x`. -/
theorem regularTensorIso_inv_apply (N : LeftDifferentialGradedModule.{u, v} A)
    (n : ℤ) (x : N.X n) :
    ModuleCat.Hom.hom ((regularTensorIso N).inv.f n) x =
      regularCoevaluationValue N n x := by rfl

/-- Evaluate a homogeneous element of a right module against a homogeneous algebra element. -/
def rightRegularEvaluationValue (M : DifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (x : M.X p) (a : A.X q) : M.X n :=
  cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) h) (M.smul p q x a)

/-- Evaluation against the regular left module is bilinear. -/
def rightRegularEvaluationComponent (M : DifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) :
    baseTensor (R := R) (M.X p) (A.leftRegularModule.X q) ⟶ M.X n :=
  ModuleCat.TensorProduct.lift R <| LinearMap.mk₂ R
    (rightRegularEvaluationValue M n p q h)
    (by intro x y a; subst n; exact LinearMap.congr_fun ((M.smul p q).map_add x y) a)
    (by intro r x a; subst n; exact LinearMap.congr_fun ((M.smul p q).map_smul r x) a)
    (by intro x a b; subst n; exact (M.smul p q x).map_add a b)
    (by intro r x a; subst n; exact (M.smul p q x).map_smul r a)

/-- Evaluation on the raw total tensor with the regular left module. -/
def rightRegularEvaluationDesc (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    rawTerm M A.leftRegularModule n ⟶ M.X n :=
  mapBifunctorDesc (K₁ := rightComplex M) (K₂ := leftComplex A.leftRegularModule)
    (F := baseBifunctor (R := R)) (c := up ℤ)
    (fun p q h ↦ rightRegularEvaluationComponent M n p q h)

/-- The raw evaluation map for tensoring with the regular left module. -/
def rightRegularEvaluationRaw (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    rawTerm M A.leftRegularModule n →ₗ[R] M.X n :=
  (rightRegularEvaluationDesc M n).hom

private theorem rightRegularEvaluationRaw_ι_tmul (M : DifferentialGradedModule.{u, v} A)
    (n p q : ℤ) (h : p + q = n) (x : M.X p) (a : A.X q) :
    rightRegularEvaluationRaw M n
        ((ιMapBifunctor (rightComplex M) (leftComplex A.leftRegularModule)
          (baseBifunctor (R := R)) (up ℤ) p q n h).hom (x ⊗ₜ[R] a)) =
      rightRegularEvaluationValue M n p q h x a := by
  exact congrArg
    (fun f : baseTensor (R := R) (M.X p) (A.leftRegularModule.X q) ⟶ M.X n ↦
      f (x ⊗ₜ[R] a))
    (ι_mapBifunctorDesc
      (K₁ := rightComplex M) (K₂ := leftComplex A.leftRegularModule)
      (F := baseBifunctor (R := R)) (c := up ℤ)
      (fun p q h ↦ rightRegularEvaluationComponent M n p q h) p q h)

/-- Right-module evaluation kills the homogeneous balancing relations. -/
theorem rightRegularEvaluation_relations (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    relations M A.leftRegularModule n ≤
      LinearMap.ker (rightRegularEvaluationRaw M n) := by
  apply Submodule.span_le.mpr
  rintro z ⟨p, i, q, h, x, a, b, rfl⟩
  change rightRegularEvaluationRaw M n (balanceGenerator M A.leftRegularModule p i q n h x a b) = 0
  rw [balanceGenerator, map_sub, rightRegularEvaluationRaw_ι_tmul, rightRegularEvaluationRaw_ι_tmul]
  unfold rightRegularEvaluationValue
  change cast (congrArg (fun t : ℤ ↦ (M.X t : Type v)) h)
      (M.smul (p + i) q (M.smul p i x a) b) -
    cast (congrArg (fun t : ℤ ↦ (M.X t : Type v)) (balanceRightDegree p i q n h))
      (M.smul p (i + q) x (A.mul i q a b)) = 0
  rw [M.smul_mul]
  simp only [cast_cast]
  exact sub_self _

/-- Evaluation descended to `M ⊗_A A` in one degree. -/
def rightRegularEvaluationLinear (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    family M A.leftRegularModule n →ₗ[R] M.X n :=
  (relations M A.leftRegularModule n).liftQ
    (rightRegularEvaluationRaw M n) (rightRegularEvaluation_relations M n)

private theorem rightRegularEvaluationLinear_tmul (M : DifferentialGradedModule.{u, v} A)
    (p q : ℤ) (x : M.X p) (a : A.X q) :
    rightRegularEvaluationLinear M (p + q) (tmul M A.leftRegularModule x a) =
      M.smul p q x a := by
  change rightRegularEvaluationRaw M (p + q)
    ((ιMapBifunctor (rightComplex M) (leftComplex A.leftRegularModule)
      (baseBifunctor (R := R)) (up ℤ) p q (p + q) rfl).hom (x ⊗ₜ[R] a)) = _
  exact rightRegularEvaluationRaw_ι_tmul M (p + q) p q rfl x a

/-- The descended right-unit evaluation commutes with differentials. -/
theorem rightRegularEvaluation_comm (M : DifferentialGradedModule.{u, v} A)
    (i j : ℤ) (hij : (up ℤ).Rel i j) :
    ModuleCat.ofHom (rightRegularEvaluationLinear M i) ≫ M.toCochainComplex.d i j =
      (complex M A.leftRegularModule).d i j ≫
        ModuleCat.ofHom (rightRegularEvaluationLinear M j) := by
  have hj : i + 1 = j := hij
  subst j
  have hd : M.toCochainComplex.d i (i + 1) = ModuleCat.ofHom (M.d i) :=
    CochainComplex.of_d M.X (fun n ↦ ModuleCat.ofHom (M.d n)) i
  rw [hd]
  apply family_hom_ext M A.leftRegularModule
  intro p q hpq x a
  subst i
  change M.d (p + q)
      (rightRegularEvaluationLinear M (p + q) (tmul M A.leftRegularModule x a)) =
    rightRegularEvaluationLinear M ((p + q) + 1)
      ((complex M A.leftRegularModule).d (p + q) ((p + q) + 1)
        (tmul M A.leftRegularModule x a))
  rw [rightRegularEvaluationLinear_tmul, differential_tmul, map_add, map_smul,
    regularApply_cast (fun n z ↦ rightRegularEvaluationLinear M n z) (differentialLeftDegree p q),
    regularApply_cast (fun n z ↦ rightRegularEvaluationLinear M n z) (differentialRightDegree p q),
    rightRegularEvaluationLinear_tmul, rightRegularEvaluationLinear_tmul]
  exact M.comm_d p q x a
/-- The canonical cochain map `M ⊗_ A ⟶ M` induced by the right `A`-action. -/
def rightRegularEvaluation (M : DifferentialGradedModule.{u, v} A) :
    complex M A.leftRegularModule ⟶ M.toCochainComplex where
  f n := ModuleCat.ofHom (rightRegularEvaluationLinear M n)
  comm' := rightRegularEvaluation_comm M

/-- Insert the unit as the degree-zero second tensor factor. -/
def rightRegularCoevaluationValue (M : DifferentialGradedModule.{u, v} A)
    (n : ℤ) (x : M.X n) : family M A.leftRegularModule n :=
  cast (congrArg (fun i : ℤ ↦ (family M A.leftRegularModule i : Type v)) (add_zero n))
    (tmul M A.leftRegularModule x A.one)

/-- Insertion of the unit as the second factor is linear in each degree. -/
def rightRegularCoevaluationLinear (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    M.X n →ₗ[R] family M A.leftRegularModule n where
  toFun := rightRegularCoevaluationValue M n
  map_add' := by
    intro x y
    unfold rightRegularCoevaluationValue
    rw [show tmul M A.leftRegularModule (x + y) A.one = _ from
      (tmulLeft M A.leftRegularModule A.one).map_add x y]
    exact regularCast_add (family M A.leftRegularModule) (add_zero n) _ _
  map_smul' := by
    intro r x
    unfold rightRegularCoevaluationValue
    rw [show tmul M A.leftRegularModule (r • x) A.one = _ from
      (tmulLeft M A.leftRegularModule A.one).map_smul r x]
    exact regularCast_smul (family M A.leftRegularModule) (add_zero n) r _

/-- Right-unit coevaluation commutes with differentials. -/
theorem rightRegularCoevaluation_comm (M : DifferentialGradedModule.{u, v} A)
    (i j : ℤ) (hij : (up ℤ).Rel i j) :
    ModuleCat.ofHom (rightRegularCoevaluationLinear M i) ≫
        (complex M A.leftRegularModule).d i j =
      M.toCochainComplex.d i j ≫ ModuleCat.ofHom (rightRegularCoevaluationLinear M j) := by
  have hj : i + 1 = j := hij
  subst j
  have hd : M.toCochainComplex.d i (i + 1) = ModuleCat.ofHom (M.d i) :=
    CochainComplex.of_d M.X (fun n ↦ ModuleCat.ofHom (M.d n)) i
  rw [hd]
  apply ModuleCat.hom_ext
  ext x
  change (complex M A.leftRegularModule).d i (i + 1) (rightRegularCoevaluationValue M i x) =
    rightRegularCoevaluationValue M (i + 1) (M.d i x)
  unfold rightRegularCoevaluationValue
  erw [regularApply_cast (fun n z ↦ (complex M A.leftRegularModule).d n (n + 1) z)
    (add_zero i), differential_tmul]
  have hz : A.leftRegularModule.d 0 A.one = 0 := A.d_one_eq_zero
  erw [hz, show tmul M A.leftRegularModule x (0 : A.leftRegularModule.X 1) = 0 from
    (tmulRight M A.leftRegularModule x).map_zero,
    regularCast_zero, smul_zero]
  all_goals try omega
  simp only [add_zero]
  erw [cast_cast]
  rfl

/-- The cochain map `M ⟶ M ⊗_A A` which inserts the unit in the second factor. -/
def rightRegularCoevaluation (M : DifferentialGradedModule.{u, v} A) :
    M.toCochainComplex ⟶ complex M A.leftRegularModule where
  f n := ModuleCat.ofHom (rightRegularCoevaluationLinear M n)
  comm' := rightRegularCoevaluation_comm M

/-- Right-unit evaluation followed by coevaluation is the identity. -/
theorem rightRegularEvaluation_comp_coevaluation (M : DifferentialGradedModule.{u, v} A) :
    rightRegularEvaluation M ≫ rightRegularCoevaluation M =
      𝟙 (complex M A.leftRegularModule) := by
  apply hom_ext M A.leftRegularModule
  intro p q x a
  change rightRegularCoevaluationValue M (p + q)
    (rightRegularEvaluationLinear M (p + q) (tmul M A.leftRegularModule x a)) = tmul M A.leftRegularModule x a
  rw [rightRegularEvaluationLinear_tmul]
  have h := congrArg
    (cast (congrArg (fun n : ℤ ↦ (family M A.leftRegularModule n : Type v))
      (add_zero (p + q))))
    (tmul_smul M A.leftRegularModule p q 0 x a A.one)
  simp only [cast_cast] at h
  change _ = cast (congrArg (fun n : ℤ ↦ (family M A.leftRegularModule (p + n) : Type v))
    (add_zero q)) (tmul M A.leftRegularModule x (A.mul q 0 a A.one)) at h
  rw [← regularApply_cast (fun n (a : A.X n) ↦ tmul M A.leftRegularModule x a)
    (add_zero q), A.mul_one] at h
  simpa only [rightRegularCoevaluationValue, cast_cast, cast_eq] using h
/-- Right-unit coevaluation followed by evaluation is the identity. -/
theorem rightRegularCoevaluation_comp_evaluation (M : DifferentialGradedModule.{u, v} A) :
    rightRegularCoevaluation M ≫ rightRegularEvaluation M = 𝟙 M.toCochainComplex := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  ext x
  change rightRegularEvaluationLinear M n (rightRegularCoevaluationValue M n x) = x
  rw [rightRegularCoevaluationValue,
    regularApply_cast (fun n z ↦ rightRegularEvaluationLinear M n z) (add_zero n),
    rightRegularEvaluationLinear_tmul]
  have h := M.smul_one 1 n x
  simp only [one_smul] at h
  rw [h, cast_cast]
  rfl
/-- The regular left DG module is the right unit for relative tensor product. -/
@[stacks 09LL "regular differential graded module is a relative tensor right unit"]
def rightRegularTensorIso (M : DifferentialGradedModule.{u, v} A) :
    complex M A.leftRegularModule ≅ M.toCochainComplex where
  hom := rightRegularEvaluation M
  inv := rightRegularCoevaluation M
  hom_inv_id := rightRegularEvaluation_comp_coevaluation M
  inv_hom_id := rightRegularCoevaluation_comp_evaluation M

/-- The right-unit isomorphism evaluates a pure tensor by the right module action. -/
theorem rightRegularTensorIso_hom_tmul (M : DifferentialGradedModule.{u, v} A)
    (p q : ℤ) (x : M.X p) (a : A.X q) :
    ModuleCat.Hom.hom ((rightRegularTensorIso M).hom.f (p + q))
        (tmul M A.leftRegularModule x a) = M.smul p q x a := by
  exact rightRegularEvaluationLinear_tmul M p q x a

end DifferentialGradedModule.TensorProduct
