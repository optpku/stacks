module

public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded

/-!
# Bimodule Actions and Endomorphism DGAs

A compatible left action on a fixed right differential graded module is represented intrinsically
by a DGA map into its endomorphism DGA in the differential graded category of right modules.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open ComplexShape HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {B : CochainDGAlgebra.{u, w} R}

/-- The endomorphism DGA of a right differential graded `B`-module, formed in the differential
graded category `DGMod(B)`. -/
@[stacks 0FQI "endomorphism DGA of a right differential graded module"]
def endomorphismDGA (M : DifferentialGradedModule.{u, v} B) : CochainDGAlgebra.{u, v} R :=
  @DifferentialGradedCategory.endomorphismDGA R _
    (DifferentialGradedModule.{u, v} B) (differentialGradedCategory B) M

/-- Degree `n` of the endomorphism DGA is the module of degree-`n` right-`B`-linear maps. -/
@[stacks 0FQI "endomorphism DGA graded component"]
theorem endomorphismDGA_X (M : DifferentialGradedModule.{u, v} B) (n : ℤ) :
    M.endomorphismDGA.X n = ModuleCat.of R (GradedHom B M M n) := by
  rfl

/-- The carrier equality underlying `endomorphismDGA_X`. -/
@[stacks 0FQI "carrier identification for the endomorphism DGA"]
theorem endomorphismDGATypeEq (M : DifferentialGradedModule.{u, v} B) (n : ℤ) :
    (M.endomorphismDGA.X n : Type v) = GradedHom B M M n := by
  rfl

end DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

/-- A compatible differential graded left `A`-action on a fixed right differential graded
`B`-module. -/
@[stacks 09S9]
structure LeftAction (A : CochainDGAlgebra.{u, w} R)
    (M : DifferentialGradedModule.{u, v} B) where
  /-- The homogeneous left action `A^i × M^p ⟶ M^(i + p)`. -/
  leftMul (i p : ℤ) : A.X i →ₗ[R] M.X p →ₗ[R] M.X (i + p)
  /-- Multiplication in `A` acts by successive left actions. -/
  left_assoc (i j p : ℤ) (a : A.X i) (b : A.X j) (x : M.X p) :
    leftMul (i + j) p (A.mul i j a b) x =
      cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_assoc i j p).symm)
        (leftMul i (j + p) a (leftMul j p b x))
  /-- The unit of `A` acts as the identity. -/
  one_left (p : ℤ) (x : M.X p) :
    leftMul 0 p A.one x =
      cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (zero_add p).symm) x
  /-- The left `A`-action commutes with the right `B`-action. -/
  comm_right (i p j : ℤ) (a : A.X i) (x : M.X p) (b : B.X j) :
    cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_assoc i p j))
        (M.smul (i + p) j (leftMul i p a x) b) =
      leftMul i (p + j) a (M.smul p j x b)
  /-- The differential satisfies the graded Leibniz rule for the left action. -/
  d_leftMul (i p : ℤ) (a : A.X i) (x : M.X p) :
    M.d (i + p) (leftMul i p a x) =
      cast
          (congrArg (fun n : ℤ ↦ (M.X n : Type v))
            (CochainDGAlgebra.leftLeibnizIndex i p))
          (leftMul (i + 1) p (A.d i a) x) +
        (i.negOnePow : R) •
          cast
            (congrArg (fun n : ℤ ↦ (M.X n : Type v))
              (CochainDGAlgebra.rightLeibnizIndex i p))
            (leftMul i (p + 1) a (M.d p x))

namespace LeftAction

variable {M : DifferentialGradedModule.{u, v} B}

private theorem endomorphism_cast_add (X : ℤ → ModuleCat.{v} R)
    {p q : ℤ} (h : p = q) (x y : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h) (x + y) =
      cast (congrArg (fun n ↦ (X n : Type v)) h) x +
        cast (congrArg (fun n ↦ (X n : Type v)) h) y := by
  cases h
  rfl

private theorem endomorphism_cast_sub (X : ℤ → ModuleCat.{v} R)
    {p q : ℤ} (h : p = q) (x y : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h) (x - y) =
      cast (congrArg (fun n ↦ (X n : Type v)) h) x -
        cast (congrArg (fun n ↦ (X n : Type v)) h) y := by
  cases h
  rfl

private theorem endomorphism_cast_smul (X : ℤ → ModuleCat.{v} R)
    {p q : ℤ} (h : p = q) (r : R) (x : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n ↦ (X n : Type v)) h) x := by
  cases h
  rfl

private theorem endomorphism_castLinearMap_apply {P Q Q' : ModuleCat.{v} R}
    (h : Q = Q') (f : P →ₗ[R] Q) (x : P) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun N : ModuleCat.{v} R ↦ (N : Type v)) h) (f x) := by
  cases h
  rfl

private theorem endomorphism_smul_cast (M : DifferentialGradedModule.{u, v} B)
    {p q : ℤ} (h : p = q) (j : ℤ) (x : M.X p) (b : B.X j) :
    M.smul q j (cast (congrArg (fun n ↦ (M.X n : Type v)) h) x) b =
      cast (congrArg (fun n ↦ (M.X n : Type v)) (congrArg (fun n ↦ n + j) h))
        (M.smul p j x b) := by
  cases h
  rfl

private theorem endomorphism_family_cast {F G : ℤ → Type v}
    (f : ∀ p, F p → G p) {p q : ℤ} (h : p = q) (x : F p) :
    f q (cast (congrArg F h) x) = cast (congrArg G h) (f p x) := by
  cases h
  rfl

private theorem endomorphism_gradedHom_cast_apply
    {i j : ℤ} (h : i = j) (f : DifferentialGradedModule.GradedHom B M M i)
    (p : ℤ) (x : M.X p) :
    (castHom h f : DifferentialGradedModule.GradedHom B M M j) p x =
      cast (congrArg (fun k ↦ (M.X (p + k) : Type v)) h) (f p x) := by
  cases h
  rfl

private theorem endomorphism_mul_apply
    (i j p : ℤ) (f : DifferentialGradedModule.GradedHom B M M i)
    (g : DifferentialGradedModule.GradedHom B M M j) (x : M.X p) :
    (M.endomorphismDGA.mul i j f g : DifferentialGradedModule.GradedHom B M M (i + j)).1
      p x =
      cast (congrArg (fun k ↦ (M.X k : Type v)) (by omega : (p + j) + i = p + (i + j)))
        (f (p + j) (g p x)) := by
  change (castHom (add_comm j i) (DifferentialGradedModule.gradedHomComp f g)) p x = _
  rw [endomorphism_gradedHom_cast_apply]
  change cast _ (ModuleCat.castLinearMap _ ((f (p + j)).comp (g p)) x) = _
  simp only [endomorphism_castLinearMap_apply, LinearMap.comp_apply, cast_cast]

private theorem endomorphism_d_apply (i p : ℤ)
    (f : DifferentialGradedModule.GradedHom B M M i) (x : M.X p) :
    (M.endomorphismDGA.d i f : DifferentialGradedModule.GradedHom B M M (i + 1)).1 p x =
      cast (congrArg (fun k ↦ (M.X k : Type v))
        (DifferentialGradedModule.gradedHom_differential_left_index p i))
          (M.d (p + i) (f p x)) -
      (i.negOnePow : R) •
        cast (congrArg (fun k ↦ (M.X k : Type v))
          (DifferentialGradedModule.gradedHom_differential_right_index p i))
            (f (p + 1) (M.d p x)) := by
  change (((DifferentialGradedCategory.homComplex M M).d i (i + 1)).hom f :
    DifferentialGradedModule.GradedHom B M M (i + 1)).1 p x = _
  dsimp only [DifferentialGradedCategory.homComplex]
  rw [CochainComplex.of_d]
  change (DifferentialGradedModule.gradedHomDifferential i f) p x = _
  change (ModuleCat.castLinearMap
      (congrArg M.X (DifferentialGradedModule.gradedHom_differential_left_index p i))
      ((M.d (p + i)).comp (f p)) -
    (i.negOnePow : R) • ModuleCat.castLinearMap
      (congrArg M.X (DifferentialGradedModule.gradedHom_differential_right_index p i))
      ((f (p + 1)).comp (M.d p))) x = _
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, endomorphism_castLinearMap_apply,
    LinearMap.comp_apply]

private theorem endomorphism_leftAction_ext {rho sigma : LeftAction A M}
    (h : rho.leftMul = sigma.leftMul) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl

private theorem endomorphism_dgaHom_ext
    {P : CochainDGAlgebra.{u, w} R} {Q : CochainDGAlgebra.{u, v} R}
    {tau sigma : CochainDGAlgebra.Hom P Q} (h : tau.map = sigma.map) : tau = sigma := by
  cases tau
  cases sigma
  cases h
  rfl

/-- A compatible left action evaluates on homogeneous algebra and module elements. -/
@[stacks 0FQI "evaluation of a compatible left action"]
instance : CoeFun (LeftAction A M)
    (fun _ ↦ ∀ i p : ℤ, A.X i → M.X p → M.X (i + p)) where
  coe rho := fun i p a x ↦ rho.leftMul i p a x

/-- Coercion to a function is evaluation of the homogeneous left action. -/
@[stacks 0FQI "left action coercion evaluation", simp]
theorem coe_apply (rho : LeftAction A M) (i p : ℤ) (a : A.X i) (x : M.X p) :
    rho i p a x = rho.leftMul i p a x := by
  rfl

/-- The degree-`i` right-`B`-linear endomorphism defined by a homogeneous left action. -/
@[stacks 0FQI "graded endomorphism induced by a left action"]
def toGradedHomValue (rho : LeftAction A M) (i : ℤ) (a : A.X i) :
    DifferentialGradedModule.GradedHom B M M i :=
  ⟨fun p ↦ ModuleCat.castLinearMap (congrArg M.X (add_comm i p)) (rho.leftMul i p a), by
    intro p j x b
    change ModuleCat.castLinearMap _ (rho.leftMul i (p + j) a) (M.smul p j x b) = _
    simp only [endomorphism_castLinearMap_apply]
    rw [← rho.comm_right i p j a x b,
      endomorphism_smul_cast M (add_comm i p)]
    simp only [cast_cast]⟩

/-- The homogeneous endomorphism-DGA value defined by a compatible left action. -/
@[stacks 0FQI "endomorphism DGA value induced by a left action"]
def toEndomorphismValue (rho : LeftAction A M) (i : ℤ) (a : A.X i) :
    M.endomorphismDGA.X i :=
  cast (DifferentialGradedModule.endomorphismDGATypeEq M i).symm
    (rho.toGradedHomValue i a)

variable {M₀ : DifferentialGradedModule.{u, v} B}

/-- A compatible left action gives a DGA map into the endomorphism DGA in `DGMod(B)`. -/
@[stacks 0FQI "DGA map induced by a compatible left action"]
def toEndomorphismDGAHom (rho : LeftAction A M₀) :
    CochainDGAlgebra.Hom A M₀.endomorphismDGA where
  map i :=
    { toFun := rho.toEndomorphismValue i
      map_add' := by
        intro a b
        apply Subtype.ext
        funext p
        apply LinearMap.ext
        intro x
        change ModuleCat.castLinearMap (congrArg M₀.X (add_comm i p))
          (rho.leftMul i p (a + b)) x =
          ModuleCat.castLinearMap (congrArg M₀.X (add_comm i p))
            (rho.leftMul i p a) x +
          ModuleCat.castLinearMap (congrArg M₀.X (add_comm i p))
            (rho.leftMul i p b) x
        simp only [endomorphism_castLinearMap_apply, map_add, LinearMap.add_apply]
        exact endomorphism_cast_add M₀.X (add_comm i p) _ _
      map_smul' := by
        intro r a
        apply Subtype.ext
        funext p
        apply LinearMap.ext
        intro x
        change ModuleCat.castLinearMap (congrArg M₀.X (add_comm i p))
          (rho.leftMul i p (r • a)) x =
          r • ModuleCat.castLinearMap (congrArg M₀.X (add_comm i p))
            (rho.leftMul i p a) x
        simp only [endomorphism_castLinearMap_apply, map_smul, LinearMap.smul_apply]
        exact endomorphism_cast_smul M₀.X (add_comm i p) r _ }
  comm_d := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro x
    change (M₀.endomorphismDGA.d i (rho.toGradedHomValue i a) :
      DifferentialGradedModule.GradedHom B M₀ M₀ (i + 1)).1 p x =
      ModuleCat.castLinearMap (congrArg M₀.X (add_comm (i + 1) p))
        (rho.leftMul (i + 1) p (A.d i a)) x
    rw [endomorphism_d_apply]
    dsimp only [toGradedHomValue]
    simp only [endomorphism_castLinearMap_apply]
    rw [endomorphism_family_cast (fun p x ↦ M₀.d p x) (add_comm i p), rho.d_leftMul]
    simp only [cast_cast]
    rw [endomorphism_cast_add M₀.X (by omega : i + p + 1 = p + (i + 1)),
      endomorphism_cast_smul M₀.X (by omega : i + p + 1 = p + (i + 1))]
    simp only [cast_cast, add_sub_cancel_right]
  map_one := by
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg M₀.X (add_comm 0 p))
      (rho.leftMul 0 p A.one) x =
      ModuleCat.castLinearMap (congrArg M₀.X (add_zero p).symm) LinearMap.id x
    simp only [endomorphism_castLinearMap_apply, LinearMap.id_apply, rho.one_left,
      cast_cast]
  map_mul := by
    intro i j a b
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg M₀.X (add_comm (i + j) p))
      (rho.leftMul (i + j) p (A.mul i j a b)) x =
      (M₀.endomorphismDGA.mul i j (rho.toGradedHomValue i a)
        (rho.toGradedHomValue j b) : DifferentialGradedModule.GradedHom B M₀ M₀ (i + j)).1 p x
    rw [endomorphism_mul_apply]
    dsimp only [toGradedHomValue]
    simp only [endomorphism_castLinearMap_apply]
    rw [rho.left_assoc, endomorphism_family_cast
      (fun p x ↦ rho.leftMul i p a x) (add_comm j p)]
    simp only [cast_cast]

/-- Extract the degree-`i` right-`B`-linear map from a homogeneous endomorphism-DGA value. -/
@[stacks 0FQI "graded map extracted from an endomorphism DGA map"]
def ofEndomorphismGradedHom (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA)
    (i : ℤ) (a : A.X i) : DifferentialGradedModule.GradedHom B M₀ M₀ i :=
  cast (DifferentialGradedModule.endomorphismDGATypeEq M₀ i) (tau i a)

/-- The left-action value recovered from a DGA map into `End_{DGMod(B)}(M)`. -/
@[stacks 0FQI "left action value recovered from an endomorphism DGA map"]
def ofEndomorphismValue (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA)
    (i p : ℤ) (a : A.X i) (x : M₀.X p) : M₀.X (i + p) :=
  cast (congrArg (fun n : ℤ ↦ (M₀.X n : Type v)) (add_comm p i))
    (ofEndomorphismGradedHom tau i a p x)

/-- The recovered action by a fixed homogeneous algebra element as a linear map. -/
@[stacks 0FQI "right-linear action value recovered from an endomorphism DGA map"]
def ofEndomorphismRight (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA)
    (i p : ℤ) (a : A.X i) : M₀.X p →ₗ[R] M₀.X (i + p) where
  toFun := ofEndomorphismValue tau i p a
  map_add' := by
    intro x y
    dsimp only [ofEndomorphismValue]
    rw [map_add]
    exact endomorphism_cast_add M₀.X (add_comm p i) _ _
  map_smul' := by
    intro r x
    dsimp only [ofEndomorphismValue, RingHom.id_apply]
    rw [map_smul]
    exact endomorphism_cast_smul M₀.X (add_comm p i) r _

/-- The homogeneous left action recovered from a DGA map into `End_{DGMod(B)}(M)`. -/
@[stacks 0FQI "left action map recovered from an endomorphism DGA map"]
def ofEndomorphismLeftMul (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA)
    (i p : ℤ) : A.X i →ₗ[R] M₀.X p →ₗ[R] M₀.X (i + p) where
  toFun := ofEndomorphismRight tau i p
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    change cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p i))
      (((tau.map i (a + b)).1 p) x) = _
    rw [map_add]
    exact endomorphism_cast_add M₀.X (add_comm p i) _ _
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro x
    change cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p i))
      (((tau.map i (r • a)).1 p) x) = _
    rw [map_smul]
    exact endomorphism_cast_smul M₀.X (add_comm p i) r _

/-- Recover a compatible left action from a DGA map into the endomorphism DGA in `DGMod(B)`. -/
@[stacks 0FQI "left action recovered from an endomorphism DGA map"]
def ofEndomorphismDGAHom (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA) :
    LeftAction A M₀ where
  leftMul := ofEndomorphismLeftMul tau
  left_assoc := by
    intro i j p a b x
    change cast _ (((tau.map (i + j) (A.mul i j a b)).1 p) x) =
      cast _ (cast _ (((tau.map i a).1 (j + p))
        (cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p j))
          (((tau.map j b).1 p) x))))
    rw [tau.map_mul]
    rw [endomorphism_mul_apply]
    rw [endomorphism_family_cast (fun p x ↦ ((tau.map i a).1 p) x) (add_comm p j)]
    simp only [cast_cast]
  one_left := by
    intro p x
    change cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p 0))
      (((tau.map 0 A.one).1 p) x) = _
    rw [tau.map_one]
    change cast _ (ModuleCat.castLinearMap (congrArg M₀.X (add_zero p).symm)
      LinearMap.id x) = _
    simp only [endomorphism_castLinearMap_apply, LinearMap.id_apply, cast_cast]
  comm_right := by
    intro i p j a x b
    change cast _ (M₀.smul (i + p) j
      (cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p i))
        ((ofEndomorphismGradedHom tau i a) p x)) b) =
      cast _ ((ofEndomorphismGradedHom tau i a) (p + j) (M₀.smul p j x b))
    rw [endomorphism_smul_cast M₀ (add_comm p i),
      (ofEndomorphismGradedHom tau i a).property p j x b]
    simp only [cast_cast]
  d_leftMul := by
    intro i p a x
    have ht : tau.map (i + 1) (A.d i a) = M₀.endomorphismDGA.d i (tau.map i a) :=
      (LinearMap.congr_fun (tau.comm_d i (i + 1) (by change i + 1 = i + 1; rfl)) a).symm
    change M₀.d (i + p)
      (cast (congrArg (fun n ↦ (M₀.X n : Type v)) (add_comm p i))
        (((tau.map i a).1 p) x)) =
      cast _ (cast _ (((tau.map (i + 1) (A.d i a)).1 p) x)) +
      (i.negOnePow : R) • cast _ (cast _ (((tau.map i a).1 (p + 1)) (M₀.d p x)))
    rw [endomorphism_family_cast (fun p x ↦ M₀.d p x) (add_comm p i), ht]
    rw [endomorphism_d_apply]
    simp only [cast_cast]
    rw [endomorphism_cast_sub M₀.X (by omega : p + (i + 1) = i + p + 1),
      endomorphism_cast_smul M₀.X (by omega : p + (i + 1) = i + p + 1)]
    simp only [cast_cast, sub_add_cancel]

/-- Lemma 22.28.2 (0FQI): compatible differential graded left `A`-actions on a fixed right
differential graded `B`-module `M` are equivalent to DGA maps
`CochainDGAlgebra.Hom A M.endomorphismDGA`. -/
@[stacks 0FQI "bimodule actions as maps to the endomorphism DGA"]
def equivEndomorphismDGAHom (A : CochainDGAlgebra.{u, w} R)
    (M : DifferentialGradedModule.{u, v} B) :
    LeftAction A M ≃ CochainDGAlgebra.Hom A M.endomorphismDGA where
  toFun := toEndomorphismDGAHom
  invFun := ofEndomorphismDGAHom
  left_inv := by
    intro rho
    apply endomorphism_leftAction_ext
    funext i p
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change cast (congrArg (fun n ↦ (M.X n : Type v)) (add_comm p i))
      (ModuleCat.castLinearMap (congrArg M.X (add_comm i p)) (rho.leftMul i p a) x) = _
    simp only [endomorphism_castLinearMap_apply, cast_cast, cast_eq]
  right_inv := by
    intro tau
    have h : (toEndomorphismDGAHom (ofEndomorphismDGAHom tau)).map = tau.map := by
      funext i
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      funext p
      apply LinearMap.ext
      intro x
      change ModuleCat.castLinearMap (congrArg M.X (add_comm i p))
        (ofEndomorphismLeftMul tau i p a) x = (((tau.map i a).1 p) x)
      rw [endomorphism_castLinearMap_apply]
      change cast (congrArg (fun n ↦ (M.X n : Type v)) (add_comm i p))
        (cast (congrArg (fun n ↦ (M.X n : Type v)) (add_comm p i))
          (((tau.map i a).1 p) x)) = _
      simp only [cast_cast, cast_eq]
    exact endomorphism_dgaHom_ext h

/-- The canonical equivalence sends a left action to its endomorphism-DGA map. -/
@[stacks 0FQI "forward map of the action-endomorphism equivalence", simp]
theorem equivEndomorphismDGAHom_apply (rho : LeftAction A M₀) :
    equivEndomorphismDGAHom A M₀ rho = rho.toEndomorphismDGAHom := by
  rfl

/-- The inverse canonical equivalence recovers the homogeneous left action. -/
@[stacks 0FQI "inverse map of the action-endomorphism equivalence", simp]
theorem equivEndomorphismDGAHom_symm_apply
    (tau : CochainDGAlgebra.Hom A M₀.endomorphismDGA) :
    (equivEndomorphismDGAHom A M₀).symm tau = ofEndomorphismDGAHom tau := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_mul_summand
    (i j n : ℤ) (h : i + j = n) (i' j' m : ℤ) (h' : i' + j' = m)
    (a : A.opposite.X i) (b : B.X j) (a' : A.opposite.X i') (b' : B.X j') :
    (CochainDGAlgebra.enveloping A B).mul n m
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j n h).hom (a ⊗ₜ[R] b))
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' m h').hom
          (a' ⊗ₜ[R] b')) =
      ((j * i').negOnePow : R) •
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B (i + i') (j + j') (n + m)
          (by omega)).hom
          ((A.opposite.mul i i' a a') ⊗ₜ[R] (B.mul j j' b b'))) := by
  subst n
  subst m
  change ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl ≫
    CochainDGAlgebra.Tensor.mulDesc A.opposite B (i + j) (i' + j')).hom (a ⊗ₜ[R] b))
      ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' (i' + j') rfl).hom
        (a' ⊗ₜ[R] b')) = _
  dsimp only [CochainDGAlgebra.Tensor.summandInclusion, CochainDGAlgebra.Tensor.mulDesc]
  rw [ι_mapBifunctorDesc]
  change (CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' (i' + j') rfl ≫
    CochainDGAlgebra.Tensor.rightMulDesc A.opposite B (i + j) (i' + j') i j rfl
      (a ⊗ₜ[R] b)).hom (a' ⊗ₜ[R] b') = _
  dsimp only [CochainDGAlgebra.Tensor.summandInclusion, CochainDGAlgebra.Tensor.rightMulDesc]
  rw [ι_mapBifunctorDesc]
  change (CochainDGAlgebra.Tensor.mulComponent A.opposite B i j i' j').hom
    ((a ⊗ₜ[R] b) ⊗ₜ[R] (a' ⊗ₜ[R] b')) = _
  simp [CochainDGAlgebra.Tensor.mulComponent, CochainDGAlgebra.Tensor.koszulShuffle,
    ModuleCat.TensorProduct.koszulShuffle, CochainDGAlgebra.Tensor.mulHom,
    ModuleCat.TensorProduct.lift, ModuleCat.TensorProduct.map]
  rw [← Int.coe_negOnePow R (j * i')]
  rcases Int.units_eq_one_or (j * i').negOnePow with h | h <;> rw [h] <;> simp

private theorem endomorphism_enveloping_summand_cast
    (i j n i' j' n' : ℤ) (h : i + j = n) (h' : i' + j' = n')
    (hi : i = i') (hj : j = j') (hn : n = n')
    (a : A.opposite.X i) (b : B.X j) :
    cast (congrArg (fun k ↦ ((CochainDGAlgebra.enveloping A B).X k : Type (max w x))) hn)
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j n h).hom (a ⊗ₜ[R] b)) =
      (CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' n' h').hom
        ((cast (congrArg (fun k ↦ (A.opposite.X k : Type w)) hi) a) ⊗ₜ[R]
          (cast (congrArg (fun k ↦ (B.X k : Type x)) hj) b)) := by
  subst i'
  subst j'
  subst n'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_left_right (i j : ℤ)
    (a : A.opposite.X i) (b : B.X j) :
    (CochainDGAlgebra.enveloping A B).mul i j
        (CochainDGAlgebra.Enveloping.left A B a)
        (CochainDGAlgebra.Enveloping.right A B b) =
      (CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl).hom
        (a ⊗ₜ[R] b) := by
  dsimp only [CochainDGAlgebra.Enveloping.left, CochainDGAlgebra.Enveloping.right]
  rw [endomorphism_enveloping_mul_summand]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  have h := endomorphism_enveloping_summand_cast (A := A) (B := B)
    (i + 0) (0 + j) (i + j) i j (i + j) (by omega) rfl (add_zero i) (zero_add j) rfl
    (A.opposite.mul i 0 a A.opposite.one) (B.mul 0 j B.one b)
  rw [A.opposite.mul_one, B.one_mul] at h
  simpa only [cast_eq] using h

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_right_left (i j : ℤ)
    (a : A.opposite.X i) (b : B.X j) :
    (CochainDGAlgebra.enveloping A B).mul j i
        (CochainDGAlgebra.Enveloping.right A B b)
        (CochainDGAlgebra.Enveloping.left A B a) =
      CochainDGAlgebra.oppositeSign R i j •
        cast (congrArg (fun k ↦ ((CochainDGAlgebra.enveloping A B).X k : Type (max w x)))
          (add_comm i j))
          ((CochainDGAlgebra.enveloping A B).mul i j
            (CochainDGAlgebra.Enveloping.left A B a)
            (CochainDGAlgebra.Enveloping.right A B b)) := by
  rw [endomorphism_enveloping_left_right]
  dsimp only [CochainDGAlgebra.Enveloping.left, CochainDGAlgebra.Enveloping.right]
  rw [endomorphism_enveloping_mul_summand,
    endomorphism_enveloping_summand_cast i j (i + j) i j (j + i) rfl (add_comm i j) rfl rfl (add_comm i j)]
  have h := endomorphism_enveloping_summand_cast (A := A) (B := B)
    (0 + i) (j + 0) (j + i) i j (j + i) (by omega) (add_comm i j) (zero_add i) (add_zero j) rfl
    (A.opposite.mul 0 i A.opposite.one a) (B.mul j 0 b B.one)
  rw [A.opposite.one_mul, B.mul_one] at h
  simp only [cast_eq] at h
  rw [h]
  simp only [CochainDGAlgebra.oppositeSign, mul_comm j i, cast_eq]

private theorem endomorphism_algebra_smul_cast
    {C : CochainDGAlgebra.{u, w} R} (N : DifferentialGradedModule.{u, v} C)
    (p : ℤ) {i j : ℤ} (h : i = j) (x : N.X p) (a : C.X i) :
    N.smul p j x (cast (congrArg (fun k ↦ (C.X k : Type w)) h) a) =
      cast (congrArg (fun k ↦ (N.X k : Type v)) (congrArg (p + ·) h))
        (N.smul p i x a) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_bimodule_comm
    (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (i p j : ℤ) (a : A.opposite.X i) (x : N.X p) (b : B.X j) :
    cast (congrArg (fun k ↦ (N.X k : Type v)) (by omega : (p + i) + j = p + (j + i)))
      (N.smul (p + i) j (N.smul p i x (CochainDGAlgebra.Enveloping.left A B a))
        (CochainDGAlgebra.Enveloping.right A B b)) =
      CochainDGAlgebra.oppositeSign R i j •
        cast (congrArg (fun k ↦ (N.X k : Type v)) (add_assoc p j i))
          (N.smul (p + j) i (N.smul p j x (CochainDGAlgebra.Enveloping.right A B b))
            (CochainDGAlgebra.Enveloping.left A B a)) := by
  have h := congrArg (fun z ↦ N.smul p (j + i) x z)
    (endomorphism_enveloping_right_left i j a b)
  rw [map_smul, endomorphism_algebra_smul_cast N p (add_comm i j),
    N.smul_mul, N.smul_mul] at h
  simp only [cast_cast] at h
  change cast (congrArg (fun k ↦ (N.X k : Type v)) (add_assoc p j i))
      (N.smul (p + j) i (N.smul p j x (CochainDGAlgebra.Enveloping.right A B b))
        (CochainDGAlgebra.Enveloping.left A B a)) =
    CochainDGAlgebra.oppositeSign R i j •
      cast (congrArg (fun k ↦ (N.X k : Type v))
        (by omega : (p + i) + j = p + (j + i)))
        (N.smul (p + i) j (N.smul p i x (CochainDGAlgebra.Enveloping.left A B a))
          (CochainDGAlgebra.Enveloping.right A B b)) at h
  have h' := congrArg (fun z ↦ CochainDGAlgebra.oppositeSign R i j • z) h
  simp only [endomorphism_cast_smul, cast_cast,
    CochainDGAlgebra.oppositeSign_smul_oppositeSign] at h'
  exact h'.symm

set_option backward.isDefEq.respectTransparency false in
/-- A differential graded bimodule supplies a compatible left action on its underlying right
module. -/
@[stacks 0FQI "left action extracted from a DG bimodule"]
def ofBimodule (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    LeftAction A N.toRightModule where
  leftMul := N.leftMul
  left_assoc := N.toLeftModule.smul_mul
  one_left := by
    intro p x
    change N.toLeftModule.smul 0 p A.one x =
      cast (LeftDifferentialGradedModule.zeroActionTarget (M := N.toLeftModule.X) p) x
    simpa only [one_smul] using N.toLeftModule.smul_one (1 : R) p x
  comm_right := by
    intro i p j a x b
    have h := congrArg
      (fun z ↦ cast (congrArg (fun k ↦ (N.X k : Type v))
        (by omega : p + (j + i) = i + (p + j)))
          (CochainDGAlgebra.oppositeSign R i p • z))
      (endomorphism_bimodule_comm N i p j a x b)
    change cast _ (N.smul (i + p) j
        (cast (congrArg (fun k ↦ (N.X k : Type v)) (add_comm p i))
          (CochainDGAlgebra.oppositeSign R i p •
            N.smul p i x (CochainDGAlgebra.Enveloping.left A B a)))
        (CochainDGAlgebra.Enveloping.right A B b)) =
      cast _ (CochainDGAlgebra.oppositeSign R i (p + j) •
        N.smul (p + j) i (N.smul p j x (CochainDGAlgebra.Enveloping.right A B b))
          (CochainDGAlgebra.Enveloping.left A B a))
    rw [← endomorphism_cast_smul N.X (by omega : (p + i) + j = p + (j + i)),
      ← endomorphism_cast_smul N.X (add_assoc p j i)] at h
    rw [← endomorphism_cast_smul N.X (add_assoc p j i)] at h
    rw [endomorphism_smul_cast N (add_comm p i)]
    simpa only [map_smul, LinearMap.smul_apply, ← endomorphism_cast_smul, cast_cast,
      smul_smul, CochainDGAlgebra.oppositeSign_add_right] using h
  d_leftMul := N.toLeftModule.comm_d

/-- Regard a compatible left action as a left differential graded module structure on the
fixed underlying complex. -/
@[stacks 0FQI "left DG module extracted from a compatible action"]
def toLeftModule (rho : LeftAction A M) : LeftDifferentialGradedModule.{u, v} A where
  X := M.X
  d := M.d
  smul := rho.leftMul
  d_sq := M.d_sq
  smul_one := by
    intro r p x
    rw [map_smul, LinearMap.smul_apply, rho.one_left]
    exact (endomorphism_cast_smul M.X (zero_add p).symm r x).symm
  smul_mul := rho.left_assoc
  comm_d := rho.d_leftMul

/-- The right `A.opposite`-module determined by a compatible left action. -/
@[stacks 0FQI "opposite right module induced by a compatible action"]
def toOppositeModule (rho : LeftAction A M) :
    DifferentialGradedModule.{u, v} A.opposite :=
  rho.toLeftModule.op

/-- Reassociation of the target degree for the action of a homogeneous enveloping tensor. -/
@[stacks 0FQI "degree reassociation for the enveloping action"]
theorem envelopingSmulDegree (p i j n : ℤ)
    (h : (up ℤ).π (up ℤ) (up ℤ) (i, j) = n) :
    (p + i) + j = p + n := by
  change i + j = n at h
  omega

/- The tensor lift and `mapBifunctorDesc` below place the underlying right module in the
enveloping carrier universe `max w x`; the carrier universes of `A` and `B` remain independent. -/
section EnvelopingCarrier

variable {M₀ : DifferentialGradedModule.{u, max w x} B}

/-- The action of a homogeneous pure tensor in `A.opposite ⊗[R] B`. -/
@[stacks 0FQI "pure tensor action on a DG bimodule"]
def envelopingSmulPure (rho : LeftAction A M₀) (p n i j : ℤ)
    (h : (up ℤ).π (up ℤ) (up ℤ) (i, j) = n)
    (x : M₀.X p) (a : A.opposite.X i) (b : B.X j) : M₀.X (p + n) :=
  cast (congrArg (fun k : ℤ ↦ (M₀.X k : Type (max w x)))
      (envelopingSmulDegree p i j n h))
    (M₀.smul (p + i) j (rho.toOppositeModule.smul p i x a) b)

set_option backward.isDefEq.respectTransparency false in
/-- The action map of one homogeneous tensor summand of the enveloping DGA. -/
@[stacks 0FQI "homogeneous enveloping tensor action map"]
def envelopingSmulComponent (rho : LeftAction A M₀) (p n i j : ℤ)
    (h : (up ℤ).π (up ℤ) (up ℤ) (i, j) = n) (x : M₀.X p) :
    ModuleCat.TensorProduct.obj R (A.opposite.X i) (B.X j) ⟶
      M₀.X (p + n) :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun a b ↦ envelopingSmulPure rho p n i j h x a b)
    (by
      intro a a' b
      simp only [envelopingSmulPure, map_add, LinearMap.add_apply]
      exact endomorphism_cast_add M₀.X (envelopingSmulDegree p i j n h) _ _)
    (by
      intro r a b
      simp only [envelopingSmulPure, map_smul, LinearMap.smul_apply]
      exact endomorphism_cast_smul M₀.X (envelopingSmulDegree p i j n h) r _)
    (by
      intro a b b'
      simp only [envelopingSmulPure, map_add]
      exact endomorphism_cast_add M₀.X (envelopingSmulDegree p i j n h) _ _)
    (by
      intro r a b
      simp only [envelopingSmulPure, map_smul]
      exact endomorphism_cast_smul M₀.X (envelopingSmulDegree p i j n h) r _)

/-- The action of the full degree-`n` term of the enveloping DGA on a fixed homogeneous
module element. -/
@[stacks 0FQI "descended enveloping tensor action"]
def envelopingSmulDesc (rho : LeftAction A M₀) (p n : ℤ) (x : M₀.X p) :
    (CochainDGAlgebra.enveloping A B).X n ⟶ M₀.X (p + n) :=
  mapBifunctorDesc (K₁ := A.opposite.toCochainComplex) (K₂ := B.toCochainComplex)
    (F := ModuleCat.TensorProduct.functor.{u, w, x} R) (c := up ℤ)
    (fun i j h ↦ envelopingSmulComponent rho p n i j h x)

private theorem endomorphism_enveloping_hom_ext (n : ℤ)
    {P : ModuleCat.{max w x} R}
    {f g : (CochainDGAlgebra.enveloping A B).X n ⟶ P}
    (h : ∀ (i j : ℤ) (hij : i + j = n) (a : A.opposite.X i) (b : B.X j),
      f ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
        (ModuleCat.TensorProduct.functor R) (up ℤ) i j n hij).hom (a ⊗ₜ[R] b)) =
      g ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
        (ModuleCat.TensorProduct.functor R) (up ℤ) i j n hij).hom (a ⊗ₜ[R] b))) :
    f = g := by
  apply mapBifunctor.hom_ext
  intro i j hij
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  exact h i j hij a b

private theorem endomorphism_envelopingSmulDesc_tmul (rho : LeftAction A M₀)
    (p n i j : ℤ) (h : i + j = n) (x : M₀.X p)
    (a : A.opposite.X i) (b : B.X j) :
    (envelopingSmulDesc rho p n x).hom
      ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
        (ModuleCat.TensorProduct.functor R) (up ℤ) i j n h).hom (a ⊗ₜ[R] b)) =
      envelopingSmulPure rho p n i j h x a b := by
  change ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
    (ModuleCat.TensorProduct.functor R) (up ℤ) i j n h ≫
    envelopingSmulDesc rho p n x).hom) (a ⊗ₜ[R] b) = _
  dsimp only [envelopingSmulDesc]
  rw [ι_mapBifunctorDesc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The descended enveloping action is additive in the module input. -/
@[stacks 0FQI "additivity of the descended enveloping action"]
theorem envelopingSmulDesc_add (rho : LeftAction A M₀) (p n : ℤ) (x y : M₀.X p) :
    (envelopingSmulDesc rho p n (x + y)).hom =
      (envelopingSmulDesc rho p n x).hom + (envelopingSmulDesc rho p n y).hom := by
  have h : envelopingSmulDesc rho p n (x + y) =
      envelopingSmulDesc rho p n x + envelopingSmulDesc rho p n y := by
    apply endomorphism_enveloping_hom_ext
    intro i j hij a b
    change (envelopingSmulDesc rho p n (x + y)).hom _ =
      (envelopingSmulDesc rho p n x).hom _ + (envelopingSmulDesc rho p n y).hom _
    rw [endomorphism_envelopingSmulDesc_tmul, endomorphism_envelopingSmulDesc_tmul,
      endomorphism_envelopingSmulDesc_tmul]
    simp only [envelopingSmulPure, map_add, LinearMap.add_apply]
    exact endomorphism_cast_add M₀.X (envelopingSmulDegree p i j n hij) _ _
  exact congrArg (fun f ↦ f.hom) h

set_option backward.isDefEq.respectTransparency false in
/-- The descended enveloping action is linear in the module input. -/
@[stacks 0FQI "linearity of the descended enveloping action"]
theorem envelopingSmulDesc_smul (rho : LeftAction A M₀) (p n : ℤ)
    (r : R) (x : M₀.X p) :
    (envelopingSmulDesc rho p n (r • x)).hom =
      r • (envelopingSmulDesc rho p n x).hom := by
  have h : envelopingSmulDesc rho p n (r • x) =
      r • envelopingSmulDesc rho p n x := by
    apply endomorphism_enveloping_hom_ext
    intro i j hij a b
    change (envelopingSmulDesc rho p n (r • x)).hom _ =
      r • (envelopingSmulDesc rho p n x).hom _
    rw [endomorphism_envelopingSmulDesc_tmul, endomorphism_envelopingSmulDesc_tmul]
    simp only [envelopingSmulPure, map_smul, LinearMap.smul_apply]
    exact endomorphism_cast_smul M₀.X (envelopingSmulDegree p i j n hij) r _
  exact congrArg (fun f ↦ f.hom) h

/-- The right action of `A.opposite ⊗[R] B` determined by commuting left `A`- and right
`B`-actions. -/
@[stacks 0FQI "enveloping DGA action of a compatible left action"]
def envelopingSmul (rho : LeftAction A M₀) (p n : ℤ) :
    M₀.X p →ₗ[R] (CochainDGAlgebra.enveloping A B).X n →ₗ[R] M₀.X (p + n) where
  toFun := fun x ↦ (envelopingSmulDesc rho p n x).hom
  map_add' := envelopingSmulDesc_add rho p n
  map_smul' := envelopingSmulDesc_smul rho p n

private theorem endomorphism_envelopingSmul_apply (rho : LeftAction A M₀)
    (p n : ℤ) (x : M₀.X p) (z : (CochainDGAlgebra.enveloping A B).X n) :
    rho.envelopingSmul p n x z = (envelopingSmulDesc rho p n x).hom z := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_envelopingSmulDesc_right (rho : LeftAction A M₀)
    (p j : ℤ) (x : M₀.X p) (b : B.X j) :
    (envelopingSmulDesc rho p j x).hom (CochainDGAlgebra.Enveloping.right A B b) =
      M₀.smul p j x b := by
  change (envelopingSmulDesc rho p j x).hom
    ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
      (ModuleCat.TensorProduct.functor R) (up ℤ) 0 j j (zero_add j)).hom
        (A.opposite.one ⊗ₜ[R] b)) = _
  rw [endomorphism_envelopingSmulDesc_tmul]
  dsimp only [envelopingSmulPure]
  have hu : rho.toOppositeModule.smul p 0 x A.opposite.one =
      cast (congrArg (fun n ↦ (M₀.X n : Type (max w x))) (add_zero p).symm) x := by
    simpa only [one_smul] using rho.toOppositeModule.smul_one (1 : R) p x
  rw [hu, endomorphism_smul_cast M₀ (add_zero p).symm]
  simp only [cast_cast, cast_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_envelopingSmulDesc_left (rho : LeftAction A M₀)
    (p i : ℤ) (x : M₀.X p) (a : A.opposite.X i) :
    (envelopingSmulDesc rho p i x).hom (CochainDGAlgebra.Enveloping.left A B a) =
      rho.toOppositeModule.smul p i x a := by
  change (envelopingSmulDesc rho p i x).hom
    ((ιMapBifunctor A.opposite.toCochainComplex B.toCochainComplex
      (ModuleCat.TensorProduct.functor R) (up ℤ) i 0 i (add_zero i)).hom
        (a ⊗ₜ[R] B.one)) = _
  rw [endomorphism_envelopingSmulDesc_tmul]
  dsimp only [envelopingSmulPure]
  have hu : M₀.smul (p + i) 0 (rho.toOppositeModule.smul p i x a) B.one =
      cast (congrArg (fun n ↦ (M₀.X n : Type (max w x))) (add_zero (p + i)).symm)
        (rho.toOppositeModule.smul p i x a) := by
    simpa only [one_smul] using
      M₀.smul_one (1 : R) (p + i) (rho.toOppositeModule.smul p i x a)
  rw [hu]
  simp only [cast_cast, cast_eq]

private theorem endomorphism_leftModule_ext {C : CochainDGAlgebra.{u, w} R}
    {M N : LeftDifferentialGradedModule.{u, v} C}
    (hX : M.X = N.X) (hd : HEq M.d N.d) (hs : HEq M.smul N.smul) : M = N := by
  cases M
  cases N
  cases hX
  cases (eq_of_heq hd)
  cases (eq_of_heq hs)
  rfl

private theorem endomorphism_module_ext {C : CochainDGAlgebra.{u, x} R}
    {M N : DifferentialGradedModule.{u, v} C}
    (hX : M.X = N.X) (hd : HEq M.d N.d) (hs : HEq M.smul N.smul) : M = N := by
  cases M
  cases N
  cases hX
  cases (eq_of_heq hd)
  cases (eq_of_heq hs)
  rfl

private theorem endomorphism_module_comm_d
    {C : CochainDGAlgebra.{u, w} R} (N : DifferentialGradedModule.{u, v} C)
    (p i : ℤ) (x : N.X p) (a : C.X i) :
    N.d (p + i) (N.smul p i x a) =
      cast (congrArg (fun k ↦ (N.X k : Type v)) (by omega : (p + 1) + i = p + i + 1))
        (N.smul (p + 1) i (N.d p x) a) +
      (p.negOnePow : R) •
        cast (congrArg (fun k ↦ (N.X k : Type v)) (by omega : p + (i + 1) = p + i + 1))
          (N.smul p (i + 1) x (C.d i a)) := by
  exact N.comm_d p i x a

private theorem endomorphism_units_smul
    {P : Type v} [AddCommGroup P] [Module R P] (i : ℤ) (x : P) :
    i.negOnePow • x = (i.negOnePow : R) • x := by
  rcases Int.units_eq_one_or i.negOnePow with h | h <;> rw [h] <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_d_summand (i j : ℤ)
    (a : A.opposite.X i) (b : B.X j) :
    (CochainDGAlgebra.enveloping A B).d (i + j)
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl).hom
          (a ⊗ₜ[R] b)) =
      (CochainDGAlgebra.Tensor.summandInclusion A.opposite B (i + 1) j (i + j + 1)
        (by omega)).hom (A.opposite.d i a ⊗ₜ[R] b) +
      (i.negOnePow : R) •
        (CochainDGAlgebra.Tensor.summandInclusion A.opposite B i (j + 1) (i + j + 1)
          (by omega)).hom (a ⊗ₜ[R] B.d j b) := by
  have h := congrArg (fun f ↦ f.hom (a ⊗ₜ[R] b))
    (CochainDGAlgebra.tensorProduct_d_on_summand A.opposite B i j)
  simpa [ModuleCat.hom_comp, ModuleCat.TensorProduct.map, endomorphism_units_smul (R := R)] using h

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_comm_d (rho : LeftAction A M₀)
    (p n : ℤ) (x : M₀.X p) (z : (CochainDGAlgebra.enveloping A B).X n) :
    M₀.d (p + n) (rho.envelopingSmul p n x z) =
      cast (DifferentialGradedModule.dLeftActionTarget (M := M₀.X) p n)
        (rho.envelopingSmul (p + 1) n (M₀.d p x) z) +
      (p.negOnePow : R) •
        cast (DifferentialGradedModule.dRightActionTarget (M := M₀.X) p n)
          (rho.envelopingSmul p (n + 1) x ((CochainDGAlgebra.enveloping A B).d n z)) := by
  let f : (CochainDGAlgebra.enveloping A B).X n →ₗ[R] M₀.X (p + n + 1) :=
    (M₀.d (p + n)).comp (envelopingSmulDesc rho p n x).hom
  let g : (CochainDGAlgebra.enveloping A B).X n →ₗ[R] M₀.X (p + n + 1) :=
    ModuleCat.castLinearMap (congrArg M₀.X (by omega : (p + 1) + n = p + n + 1))
      (envelopingSmulDesc rho (p + 1) n (M₀.d p x)).hom +
    (p.negOnePow : R) • ModuleCat.castLinearMap
      (congrArg M₀.X (by omega : p + (n + 1) = p + n + 1))
      ((envelopingSmulDesc rho p (n + 1) x).hom.comp
        ((CochainDGAlgebra.enveloping A B).d n).hom)
  have h : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply endomorphism_enveloping_hom_ext
    intro i j hij a b
    subst n
    simp only [f, g, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, endomorphism_castLinearMap_apply]
    erw [endomorphism_enveloping_d_summand (A := A) (B := B) i j a b]
    simp only [map_add, map_smul]
    repeat' erw [endomorphism_envelopingSmulDesc_tmul]
    dsimp only [envelopingSmulPure]
    rw [endomorphism_family_cast (fun k y ↦ M₀.d k y) (add_assoc p i j)]
    rw [endomorphism_module_comm_d M₀]
    have ho := endomorphism_module_comm_d rho.toOppositeModule p i x a
    change M₀.d (p + i) (rho.toOppositeModule.smul p i x a) =
      cast (congrArg (fun k ↦ (M₀.X k : Type (max w x)))
        (by omega : (p + 1) + i = p + i + 1))
        (rho.toOppositeModule.smul (p + 1) i (M₀.d p x) a) +
      (p.negOnePow : R) • cast (congrArg (fun k ↦ (M₀.X k : Type (max w x)))
        (by omega : p + (i + 1) = p + i + 1))
        (rho.toOppositeModule.smul p (i + 1) x (A.opposite.d i a)) at ho
    rw [ho]
    simp (disch := omega) only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      endomorphism_smul_cast M₀, endomorphism_cast_add M₀.X, endomorphism_cast_smul M₀.X,
      cast_cast, smul_add, smul_smul, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    all_goals abel
  have hx := LinearMap.congr_fun (congrArg (fun t ↦ t.hom) h) z
  simpa only [f, g, endomorphism_envelopingSmul_apply, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, endomorphism_castLinearMap_apply] using hx

private theorem endomorphism_module_smul_mul
    {C : CochainDGAlgebra.{u, w} R} (N : DifferentialGradedModule.{u, v} C)
    (p i j : ℤ) (x : N.X p) (a : C.X i) (b : C.X j) :
    N.smul p (i + j) x (C.mul i j a b) =
      cast (congrArg (fun k ↦ (N.X k : Type v)) (add_assoc p i j))
        (N.smul (p + i) j (N.smul p i x a) b) := by
  exact N.smul_mul p i j x a b

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_opposite_comm (rho : LeftAction A M₀)
    (p i j : ℤ) (x : M₀.X p) (a : A.opposite.X i) (b : B.X j) :
    rho.toOppositeModule.smul (p + j) i (M₀.smul p j x b) a =
      CochainDGAlgebra.oppositeSign R i j •
        cast (congrArg (fun k ↦ (M₀.X k : Type (max w x)))
          (by omega : (p + i) + j = (p + j) + i))
          (M₀.smul (p + i) j (rho.toOppositeModule.smul p i x a) b) := by
  change cast _ (CochainDGAlgebra.oppositeSign R i (p + j) •
      rho.leftMul i (p + j) a (M₀.smul p j x b)) =
    CochainDGAlgebra.oppositeSign R i j •
      cast _ (M₀.smul (p + i) j
        (cast (congrArg (fun k ↦ (M₀.X k : Type (max w x))) (add_comm i p))
          (CochainDGAlgebra.oppositeSign R i p • rho.leftMul i p a x)) b)
  rw [endomorphism_cast_smul M₀.X (add_comm i (p + j)),
    ← rho.comm_right i p j a x b, endomorphism_smul_cast M₀ (add_comm i p)]
  simp only [map_smul, LinearMap.smul_apply, cast_cast]
  rw [endomorphism_cast_smul M₀.X (by omega : (i + p) + j = (p + j) + i)]
  simp only [CochainDGAlgebra.oppositeSign_add_right, smul_smul]
  rw [mul_comm (CochainDGAlgebra.oppositeSign R i p) (CochainDGAlgebra.oppositeSign R i j)]

set_option backward.isDefEq.respectTransparency false in
private theorem endomorphism_enveloping_smul_mul (rho : LeftAction A M₀)
    (p n m : ℤ) (x : M₀.X p) (z : (CochainDGAlgebra.enveloping A B).X n)
    (z' : (CochainDGAlgebra.enveloping A B).X m) :
    rho.envelopingSmul p (n + m) x ((CochainDGAlgebra.enveloping A B).mul n m z z') =
      cast (DifferentialGradedModule.mulActionTarget (M := M₀.X) p n m)
        (rho.envelopingSmul (p + n) m (rho.envelopingSmul p n x z) z') := by
  let f := ((CochainDGAlgebra.enveloping A B).mul n m).compr₂ (rho.envelopingSmul p (n + m) x)
  let g := ((rho.envelopingSmul (p + n) m).comp (rho.envelopingSmul p n x)).compr₂
    (ModuleCat.castLinearMap (congrArg M₀.X (add_assoc p n m)) LinearMap.id)
  have h : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply endomorphism_enveloping_hom_ext
    intro i j hij a b
    have h' : ModuleCat.ofHom
        (f ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j n hij).hom
          (a ⊗ₜ[R] b))) =
      ModuleCat.ofHom
        (g ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j n hij).hom
          (a ⊗ₜ[R] b))) := by
      apply endomorphism_enveloping_hom_ext
      intro i' j' hij' a' b'
      subst n
      subst m
      simp only [f, g, ModuleCat.hom_ofHom, LinearMap.compr₂_apply, LinearMap.comp_apply,
        endomorphism_castLinearMap_apply, LinearMap.id_apply]
      change (envelopingSmulDesc rho p ((i + j) + (i' + j')) x).hom
          ((CochainDGAlgebra.enveloping A B).mul (i + j) (i' + j')
            ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl).hom
              (a ⊗ₜ[R] b))
            ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' (i' + j') rfl).hom
              (a' ⊗ₜ[R] b'))) =
        cast (congrArg (fun k ↦ (M₀.X k : Type (max w x)))
          (add_assoc p (i + j) (i' + j')))
          ((envelopingSmulDesc rho (p + (i + j)) (i' + j')
            ((envelopingSmulDesc rho p (i + j) x).hom
              ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl).hom
                (a ⊗ₜ[R] b)))).hom
            ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i' j' (i' + j') rfl).hom
              (a' ⊗ₜ[R] b')))
      rw [endomorphism_enveloping_mul_summand]
      simp only [map_smul]
      repeat' erw [endomorphism_envelopingSmulDesc_tmul]
      dsimp only [envelopingSmulPure]
      have ho := endomorphism_module_smul_mul rho.toOppositeModule p i i' x a a'
      change rho.toOppositeModule.smul p (i + i') x (A.opposite.mul i i' a a') =
        cast (congrArg (fun k ↦ (M₀.X k : Type (max w x))) (add_assoc p i i'))
          (rho.toOppositeModule.smul (p + i) i' (rho.toOppositeModule.smul p i x a) a') at ho
      rw [ho]
      simp (disch := omega) only [endomorphism_smul_cast M₀, cast_cast]
      rw [endomorphism_module_smul_mul M₀]
      simp (disch := omega) only [endomorphism_smul_cast M₀, cast_cast]
      erw [endomorphism_smul_cast rho.toOppositeModule (add_assoc p i j)]
      erw [endomorphism_opposite_comm rho (p + i) i' j]
      simp (disch := omega) only [map_smul, LinearMap.smul_apply, endomorphism_smul_cast M₀,
        endomorphism_cast_smul M₀.X, cast_cast, CochainDGAlgebra.oppositeSign, mul_comm i' j]
    exact congrArg (fun t ↦ t.hom) h'
  have hx := LinearMap.congr_fun (LinearMap.congr_fun (congrArg (fun t ↦ t.hom) h) z) z'
  simp only [f, g, ModuleCat.hom_ofHom, LinearMap.compr₂_apply, LinearMap.comp_apply,
    endomorphism_castLinearMap_apply, LinearMap.id_apply] at hx
  erw [endomorphism_envelopingSmul_apply rho p (n + m) x] at hx
  simpa only [endomorphism_envelopingSmul_apply] using hx

/-- Package a compatible left action on a fixed right module as the corresponding differential
graded bimodule over the enveloping DGA. -/
@[stacks 0FQI "DG bimodule induced by a compatible left action"]
def toBimodule (rho : LeftAction A M₀) :
    DifferentialGradedBimodule.{u, max w x, w, x} A B where
  X := M₀.X
  d := M₀.d
  smul := rho.envelopingSmul
  d_sq := M₀.d_sq
  smul_one := by
    intro r p x
    have hu : (CochainDGAlgebra.Enveloping.right A B B.one) =
        (CochainDGAlgebra.enveloping A B).one := rfl
    change (envelopingSmulDesc rho p 0 x).hom
      (r • (CochainDGAlgebra.enveloping A B).one) = _
    rw [map_smul, ← hu, endomorphism_envelopingSmulDesc_right]
    rw [← (M₀.smul p 0 x).map_smul]
    exact M₀.smul_one r p x
  smul_mul := by
    exact endomorphism_enveloping_smul_mul rho
  comm_d := by
    exact endomorphism_enveloping_comm_d rho

/-- Packaging a compatible left action preserves its fixed right differential graded module. -/
@[stacks 0FQI "right-module preservation under bimodule packaging", simp]
theorem toBimodule_toRightModule (rho : LeftAction A M₀) :
    rho.toBimodule.toRightModule = M₀ := by
  apply endomorphism_module_ext (M := rho.toBimodule.toRightModule) (N := M₀) rfl HEq.rfl
  apply heq_of_eq
  funext p j
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro b
  exact endomorphism_envelopingSmulDesc_right rho p j x b

/-- Packaging a compatible left action recovers the left module defined by that action. -/
@[stacks 0FQI "left-module preservation under bimodule packaging", simp]
theorem toBimodule_toLeftModule (rho : LeftAction A M₀) :
    rho.toBimodule.toLeftModule = rho.toLeftModule := by
  have hop : rho.toBimodule.toOppositeLeftModule = rho.toOppositeModule := by
    apply endomorphism_module_ext (M := rho.toBimodule.toOppositeLeftModule)
      (N := rho.toOppositeModule) rfl HEq.rfl
    apply heq_of_eq
    funext p i
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    exact endomorphism_envelopingSmulDesc_left rho p i x a
  change LeftDifferentialGradedModule.unop rho.toBimodule.toOppositeLeftModule = _
  rw [hop]
  apply endomorphism_leftModule_ext
    (M := LeftDifferentialGradedModule.unop rho.toOppositeModule)
    (N := rho.toLeftModule) rfl HEq.rfl
  apply heq_of_eq
  funext i p
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change (LeftDifferentialGradedModule.unop rho.toLeftModule.op).smul i p a x =
    rho.toLeftModule.smul i p a x
  exact (LeftDifferentialGradedModule.unitHom_comm_smul rho.toLeftModule i p a x).symm

set_option backward.isDefEq.respectTransparency false in
/-- Extracting the left action of a bimodule and repackaging it recovers the bimodule. -/
@[stacks 0FQI "bimodule recovery from its left action", simp]
theorem toBimodule_ofBimodule
    (N : DifferentialGradedBimodule.{u, max w x, w, x} A B) :
    (ofBimodule N).toBimodule = N := by
  apply endomorphism_module_ext (M := (ofBimodule N).toBimodule) (N := N) rfl HEq.rfl
  apply heq_of_eq
  funext p n
  apply LinearMap.ext
  intro x
  have h : ModuleCat.ofHom ((ofBimodule N).toBimodule.smul p n x) =
      ModuleCat.ofHom (N.smul p n x) := by
    apply endomorphism_enveloping_hom_ext
    intro i j hij a b
    subst n
    change (envelopingSmulDesc (ofBimodule N) p (i + j) x).hom _ = _
    rw [endomorphism_envelopingSmulDesc_tmul]
    dsimp only [envelopingSmulPure]
    have hop : (ofBimodule N).toOppositeModule.smul p i x a =
        N.smul p i x (CochainDGAlgebra.Enveloping.left A B a) :=
      LeftDifferentialGradedModule.counitHom_comm_smul N.toOppositeLeftModule p i x a
    rw [hop]
    change cast _ (N.smul (p + i) j
        (N.smul p i x (CochainDGAlgebra.Enveloping.left A B a))
        (CochainDGAlgebra.Enveloping.right A B b)) = _
    change cast (DifferentialGradedModule.mulActionTarget (M := N.X) p i j)
        (N.smul (p + i) j (N.smul p i x (CochainDGAlgebra.Enveloping.left A B a))
          (CochainDGAlgebra.Enveloping.right A B b)) =
      N.smul p (i + j) x
        ((CochainDGAlgebra.Tensor.summandInclusion A.opposite B i j (i + j) rfl).hom
          (a ⊗ₜ[R] b))
    exact (N.smul_mul p i j x (CochainDGAlgebra.Enveloping.left A B a)
      (CochainDGAlgebra.Enveloping.right A B b)).symm.trans
        (congrArg (fun z ↦ N.smul p (i + j) x z) (endomorphism_enveloping_left_right i j a b))
  exact congrArg (fun f ↦ f.hom) h

/-- The intrinsic endomorphism-DGA map induced by a differential graded bimodule. -/
@[stacks 0FQI "endomorphism DGA map induced by a DG bimodule"]
def fromBimodule (N : DifferentialGradedBimodule.{u, max w x, w, x} A B) :
    CochainDGAlgebra.Hom A N.toRightModule.endomorphismDGA :=
  toEndomorphismDGAHom (ofBimodule N)

end EnvelopingCarrier

end LeftAction

end DifferentialGradedBimodule
