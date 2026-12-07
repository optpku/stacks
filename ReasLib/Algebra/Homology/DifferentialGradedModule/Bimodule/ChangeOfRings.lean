module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Unit
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift
import all ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct

/-!
# Extension-of-Scalars Bimodules

A DGA homomorphism `f : A ⟶ B` makes the regular right `B`-module into an `(A, B)`-bimodule.
This is the canonical kernel for tensor extension of scalars.  Keeping it as a named owner avoids
reconstructing the left action in each base-change or restriction argument.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u a b v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.ChangeOfRings

variable {R : Type u} [CommRing R]

private theorem changeOfRings_ulift_cast {α β : Type b} (h : α = β)
    (h' : ULift.{a} α = ULift.{a} β) (x : α) :
    cast h' (ULift.up x) = ULift.up (cast h x) := by
  cases h
  rfl

private theorem changeOfRings_cast_add (X : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (x y : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (x + y) =
      cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x +
        cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) y := by
  cases h
  rfl

private theorem changeOfRings_cast_smul (X : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (r : R) (x : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x := by
  cases h
  rfl

private theorem changeOfRings_left_hom_ext
    {A : CochainDGAlgebra.{u, a} R} {M N : LeftDifferentialGradedModule.{u, v} A}
    {f g : LeftDifferentialGradedModule.Hom M N}
    (h : ∀ n x, f.hom n x = g.hom n x) : f = g := by
  have hh : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases hh
  rfl

private theorem changeOfRings_left_smul_heq
    {A : CochainDGAlgebra.{u, a} R} {M N : LeftDifferentialGradedModule.{u, v} A}
    (h : M = N) : HEq M.smul N.smul := by
  cases h
  rfl

private theorem changeOfRings_right_smul_heq
    {A : CochainDGAlgebra.{u, a} R} {M N : DifferentialGradedModule.{u, v} A}
    (h : M = N) : HEq M.smul N.smul := by
  cases h
  rfl

private theorem changeOfRings_hom_ext
    {A : CochainDGAlgebra.{u, a} R} {M N : DifferentialGradedModule.{u, v} A}
    {f g : DifferentialGradedModule.Hom M N}
    (h : ∀ n x, f.hom n x = g.hom n x) : f = g := by
  have hh : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases hh
  rfl

private theorem changeOfRings_map_cast {F G : ℤ → Type v}
    (f : ∀ n, F n → G n) {i j : ℤ} (h : i = j) (x : F i) :
    f j (cast (congrArg F h) x) = cast (congrArg G h) (f i x) := by
  cases h
  rfl

private theorem changeOfRings_smul_cast_left {A : CochainDGAlgebra.{u, a} R}
    (P : DifferentialGradedModule.{u, v} A) {i j : ℤ} (h : i = j)
    (n : ℤ) (x : P.X i) (b : A.X n) :
    P.smul j n (cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) h) x) b =
      cast (congrArg (fun t : ℤ ↦ (P.X (t + n) : Type v)) h) (P.smul i n x b) := by
  cases h
  rfl

private theorem changeOfRings_castLinearMap_apply {X Y Z : ModuleCat.{v} R}
    (h : Y = Z) (f : X →ₗ[R] Y) (x : X) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun Y : ModuleCat.{v} R ↦ (Y : Type v)) h) (f x) := by
  cases h
  rfl

private theorem changeOfRings_one_mul (B : CochainDGAlgebra.{u, b} R)
    (p : ℤ) (x : B.X p) :
    B.mul 0 p B.one x =
      cast (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (zero_add p).symm) x := by
  have h := congrArg
    (cast (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (zero_add p).symm))
    (B.one_mul_apply p x)
  simpa only [cast_cast, cast_eq] using h

private theorem changeOfRings_cast_zero (X : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (0 : X i) = 0 := by
  cases h
  rfl

private theorem changeOfRings_mul_one (B : CochainDGAlgebra.{u, b} R)
    (p : ℤ) (x : B.X p) :
    B.mul p 0 x B.one =
      cast (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_zero p).symm) x := by
  have h := congrArg
    (cast (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_zero p).symm))
    (B.mul_one_apply p x)
  simpa only [cast_cast, cast_eq] using h

section Heterogeneous

variable {A : CochainDGAlgebra.{u, a} R}
variable {B : CochainDGAlgebra.{u, b} R}

/-- The regular `B`-module transported to the common carrier universe `max a b`. -/
@[stacks 0BYZ "universe-lifted regular target module for extension of scalars"]
abbrev uliftRegular (B : CochainDGAlgebra.{u, b} R) :
    DifferentialGradedModule.{u, max a b} B :=
  DifferentialGradedModule.ulift.{u, b, b, a} B.regularModule

/-- The regular target multiplication after applying a DGA homomorphism. -/
@[stacks 0BYZ "heterogeneous extension-of-scalars multiplication"]
def extensionMulBase (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    A.X i →ₗ[R] B.X p →ₗ[R] B.X (i + p) :=
  (B.mul i p).comp (f.map i)

/-- The left action on the universe-lifted regular target module. -/
@[stacks 0BYZ "heterogeneous extension-of-scalars left action"]
def extensionUliftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    A.X i →ₗ[R] (uliftRegular.{u, a, b} B).X p →ₗ[R]
      (uliftRegular.{u, a, b} B).X (i + p) :=
  DifferentialGradedModule.uliftRightSmul.{u, a, b, a}
    (extensionMulBase f i p)

/-- A compatible left `A`-action on the universe-lifted regular right `B`-module. -/
@[stacks 0BYZ "heterogeneous extension-of-scalars compatible action"]
def extensionUliftAction (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.LeftAction A (uliftRegular.{u, a, b} B) where
  leftMul := extensionUliftMul f
  left_assoc := by
    intro i j p a b x
    dsimp [extensionUliftMul, extensionMulBase, uliftRegular]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_assoc i j p).symm)]
    apply congrArg ULift.up
    change B.mul (i + j) p (f.map (i + j) (A.mul i j a b)) x.down = _
    erw [f.map_mul]
    exact B.leftRegularModule.smul_mul i j p (f i a) (f j b) x.down
  one_left := by
    intro p x
    dsimp [extensionUliftMul, extensionMulBase, uliftRegular]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (zero_add p).symm)]
    apply congrArg ULift.up
    change B.mul 0 p (f.map 0 A.one) x.down = _
    erw [f.map_one]
    exact changeOfRings_one_mul B p x.down
  comm_right := by
    intro i p j a x b
    dsimp [extensionUliftMul, extensionMulBase, uliftRegular]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_assoc i p j))]
    exact congrArg ULift.up (B.mul_assoc_apply i p j (f i a) x.down b)
  d_leftMul := by
    intro i p a x
    have hf : f (i + 1) (A.d i a) = B.d i (f i a) :=
      (LinearMap.congr_fun (f.comm_d i (i + 1) (by simp)) a).symm
    dsimp [extensionUliftMul, extensionMulBase, uliftRegular]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (CochainDGAlgebra.leftLeibnizIndex i p)),
      changeOfRings_ulift_cast
        (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (CochainDGAlgebra.rightLeibnizIndex i p))]
    have h := B.leftRegularModule.comm_d i p (f i a) x.down
    rw [← hf] at h
    exact congrArg ULift.up h

/-- Extension of scalars for DGAs with independent carrier universes. -/
@[stacks 0BYZ "heterogeneous extension-of-scalars differential graded bimodule"]
def extensionUlift (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.{u, max a b, a, b} A B :=
  (extensionUliftAction f).toBimodule

/-- The universe-lifted extension action evaluates by multiplying in `B`. -/
@[simp 1100, stacks 0BYZ "heterogeneous extension-of-scalars action formula"]
theorem extensionUlift_leftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ)
    (a : A.X i) (b : (extensionUlift f).X p) :
    (extensionUlift f).leftMul i p a b =
      ULift.up (B.mul i p (f i a) b.down) := by
  change (extensionUliftAction f).toBimodule.toLeftModule.smul i p _ _ = _
  have hh := changeOfRings_left_smul_heq
    (M := (extensionUliftAction f).toBimodule.toLeftModule)
    (N := (extensionUliftAction f).toLeftModule)
    (LeftAction.toBimodule_toLeftModule (extensionUliftAction f))
  have h : (extensionUliftAction f).toBimodule.toLeftModule.smul =
      (extensionUliftAction f).toLeftModule.smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i p a b) h

/-- The right module underlying heterogeneous extension of scalars. -/
@[simp, stacks 0BYZ "heterogeneous extension-of-scalars right-module formula"]
theorem extensionUlift_toRightModule (f : CochainDGAlgebra.Hom A B) :
    (extensionUlift f).toRightModule = uliftRegular.{u, a, b} B := by
  exact LeftAction.toBimodule_toRightModule (extensionUliftAction f)

/-- The complex underlying heterogeneous extension of scalars. -/
@[simp, stacks 0BYZ "heterogeneous extension-of-scalars complex formula"]
theorem extensionUlift_toCochainComplex (f : CochainDGAlgebra.Hom A B) :
    (extensionUlift f).toCochainComplex =
      (uliftRegular.{u, a, b} B).toCochainComplex := by
  rfl

/-- The restricted regular module transported to the common carrier universe `max a b`. -/
@[stacks 09LD "universe-lifted restricted target module"]
abbrev uliftRestricted (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedModule.{u, max a b} A :=
  DifferentialGradedModule.ulift.{u, b, a, a} (f.restrictModule B.regularModule)

/-- The regular `B`-multiplication on the universe-lifted restricted module. -/
@[stacks 09LD "heterogeneous restriction-of-scalars multiplication"]
def restrictionUliftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    B.X i →ₗ[R] (uliftRestricted.{u, a, b} f).X p →ₗ[R]
      (uliftRestricted.{u, a, b} f).X (i + p) :=
  DifferentialGradedModule.uliftRightSmul.{u, b, b, a} (B.mul i p)

/-- A compatible left `B`-action on the universe-lifted restricted regular module. -/
@[stacks 09LD "heterogeneous restriction-of-scalars compatible action"]
def restrictionUliftAction (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.LeftAction B (uliftRestricted.{u, a, b} f) where
  leftMul := restrictionUliftMul f
  left_assoc := by
    intro i j p a b x
    dsimp [restrictionUliftMul, uliftRestricted]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_assoc i j p).symm)]
    apply congrArg ULift.up
    exact B.leftRegularModule.smul_mul i j p a b x.down
  one_left := by
    intro p x
    dsimp [restrictionUliftMul, uliftRestricted]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (zero_add p).symm)]
    apply congrArg ULift.up
    exact changeOfRings_one_mul B p x.down
  comm_right := by
    intro i p j a x b
    dsimp [restrictionUliftMul, uliftRestricted]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (add_assoc i p j))]
    exact congrArg ULift.up (B.mul_assoc_apply i p j a x.down (f j b))
  d_leftMul := by
    intro i p a x
    dsimp [restrictionUliftMul, uliftRestricted]
    erw [changeOfRings_ulift_cast
      (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (CochainDGAlgebra.leftLeibnizIndex i p)),
      changeOfRings_ulift_cast
        (congrArg (fun n : ℤ ↦ (B.X n : Type b)) (CochainDGAlgebra.rightLeibnizIndex i p))]
    have h := B.leftRegularModule.comm_d i p a x.down
    exact congrArg ULift.up h

/-- Restriction of scalars for DGAs with independent carrier universes. -/
@[stacks 09LD "heterogeneous restriction-of-scalars differential graded bimodule"]
def restrictionUlift (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.{u, max a b, b, a} B A :=
  (restrictionUliftAction f).toBimodule

/-- The universe-lifted restriction action evaluates by multiplication in `B`. -/
@[simp 1100, stacks 09LD "heterogeneous restriction-of-scalars action formula"]
theorem restrictionUlift_leftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ)
    (b : B.X i) (x : (restrictionUlift f).X p) :
    (restrictionUlift f).leftMul i p b x = ULift.up (B.mul i p b x.down) := by
  change (restrictionUliftAction f).toBimodule.toLeftModule.smul i p _ _ = _
  have hh := changeOfRings_left_smul_heq
    (M := (restrictionUliftAction f).toBimodule.toLeftModule)
    (N := (restrictionUliftAction f).toLeftModule)
    (LeftAction.toBimodule_toLeftModule (restrictionUliftAction f))
  have h : (restrictionUliftAction f).toBimodule.toLeftModule.smul =
      (restrictionUliftAction f).toLeftModule.smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i p b x) h

/-- The right module underlying heterogeneous restriction of scalars. -/
@[simp, stacks 09LD "heterogeneous restriction-of-scalars right-module formula"]
theorem restrictionUlift_toRightModule (f : CochainDGAlgebra.Hom A B) :
    (restrictionUlift f).toRightModule = uliftRestricted.{u, a, b} f := by
  exact LeftAction.toBimodule_toRightModule (restrictionUliftAction f)

/-- The complex underlying heterogeneous restriction of scalars. -/
@[simp, stacks 09LD "heterogeneous restriction-of-scalars complex formula"]
theorem restrictionUlift_toCochainComplex (f : CochainDGAlgebra.Hom A B) :
    (restrictionUlift f).toCochainComplex =
      (uliftRestricted.{u, a, b} f).toCochainComplex := by
  rfl

end Heterogeneous

section MaxTarget

variable {A : CochainDGAlgebra.{u, a} R}
variable {B : CochainDGAlgebra.{u, max a b} R}

/-- The left action induced on the regular right `B`-module by a DGA homomorphism `f : A ⟶ B`. -/
@[stacks 0BYZ "extension-of-scalars left action"]
def extensionMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    A.X i →ₗ[R] B.regularModule.X p →ₗ[R] B.regularModule.X (i + p) :=
  (B.mul i p).comp (f.map i)

/-- The compatible left `A`-action on the regular right `B`-module induced by `f : A ⟶ B`. -/
@[stacks 0BYZ "extension-of-scalars compatible action"]
def extensionAction (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.LeftAction A B.regularModule where
  leftMul := extensionMul f
  left_assoc := by
    intro i j p a b x
    change B.mul _ _ _ _ = _
    change B.mul (i + j) p (f.map (i + j) (A.mul i j a b)) x = _
    erw [f.map_mul]
    exact B.leftRegularModule.smul_mul i j p (f i a) (f j b) x
  one_left := by
    intro p x
    change B.mul _ _ _ _ = _
    change B.mul 0 p (f.map 0 A.one) x = _
    erw [f.map_one]
    exact changeOfRings_one_mul B p x
  comm_right := by
    intro i p j a x b
    exact B.mul_assoc_apply i p j (f i a) x b
  d_leftMul := by
    intro i p a x
    have hf : f (i + 1) (A.d i a) = B.d i (f i a) :=
      (LinearMap.congr_fun (f.comm_d i (i + 1) (by simp)) a).symm
    change B.d (i + p) (B.mul i p (f i a) x) = _
    change B.d (i + p) (B.mul i p (f i a) x) =
      cast (congrArg (fun n : ℤ ↦ (B.X n : Type _))
        (CochainDGAlgebra.leftLeibnizIndex i p))
          (B.mul (i + 1) p (f (i + 1) (A.d i a)) x) +
        (i.negOnePow : R) • cast (congrArg (fun n : ℤ ↦ (B.X n : Type _))
          (CochainDGAlgebra.rightLeibnizIndex i p)) (B.mul i (p + 1) (f i a) (B.d p x))
    erw [hf]
    exact B.leftRegularModule.comm_d i p (f i a) x

/-- The canonical `(A, B)`-bimodule associated to a DGA homomorphism `f : A ⟶ B`. -/
@[stacks 0BYZ "extension-of-scalars differential graded bimodule"]
def extension (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.{u, max a b, a, max a b} A B :=
  (extensionAction f).toBimodule

/-- The induced left action is multiplication after applying the DGA homomorphism. -/
@[simp 1100, stacks 0BYZ "extension-of-scalars action formula"]
theorem extension_leftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ)
    (a : A.X i) (b : B.X p) :
    (extension f).leftMul i p a b = B.mul i p (f i a) b := by
  change (extensionAction f).toBimodule.toLeftModule.smul i p _ _ = _
  have hh := changeOfRings_left_smul_heq
    (M := (extensionAction f).toBimodule.toLeftModule)
    (N := (extensionAction f).toLeftModule)
    (LeftAction.toBimodule_toLeftModule (extensionAction f))
  have h : (extensionAction f).toBimodule.toLeftModule.smul =
      (extensionAction f).toLeftModule.smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i p a b) h

/-- The right module underlying an extension-of-scalars bimodule is the regular target module. -/
@[simp, stacks 0BYZ "extension-of-scalars right-module formula"]
theorem extension_toRightModule (f : CochainDGAlgebra.Hom A B) :
    (extension f).toRightModule = B.regularModule := by
  exact LeftAction.toBimodule_toRightModule (extensionAction f)

private theorem extension_rightMul (f : CochainDGAlgebra.Hom A B)
    (i j : ℤ) (x : B.X i) (y : B.X j) :
    (extension f).toRightModule.smul i j x y = B.mul i j x y := by
  have hh := changeOfRings_right_smul_heq
    (M := (extension f).toRightModule) (N := B.regularModule) (extension_toRightModule f)
  have h : (extension f).toRightModule.smul = B.regularModule.smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i j x y) h

/-- The complex underlying an extension-of-scalars bimodule is the target DGA complex. -/
@[simp, stacks 0BYZ "extension-of-scalars complex formula"]
theorem extension_toCochainComplex (f : CochainDGAlgebra.Hom A B) :
    (extension f).toCochainComplex = B.toCochainComplex := by
  exact B.regularModule_toCochainComplex

/-- Left multiplication on `B`, viewed on the restriction of its regular module along
`f : A ⟶ B`. -/
@[stacks 09LD "restriction-of-scalars left action"]
def restrictionMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    B.X i →ₗ[R] (f.restrictModule B.regularModule).X p →ₗ[R]
      (f.restrictModule B.regularModule).X (i + p) :=
  B.mul i p

/-- The regular left `B`-action on the regular module restricted on the right along
`f : A ⟶ B`. -/
@[stacks 09LD "restriction-of-scalars compatible action"]
def restrictionAction (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.LeftAction B (f.restrictModule B.regularModule) where
  leftMul := restrictionMul f
  left_assoc := by
    intro i j p a b x
    change B.mul _ _ _ _ = _
    exact B.leftRegularModule.smul_mul i j p a b x
  one_left := by
    intro p x
    change B.mul _ _ _ _ = _
    exact changeOfRings_one_mul B p x
  comm_right := by
    intro i p j a x b
    exact B.mul_assoc_apply i p j a x (f j b)
  d_leftMul := by
    intro i p a x
    change B.d (i + p) (B.mul i p a x) = _
    exact B.leftRegularModule.comm_d i p a x

/-- The canonical `(B, A)`-bimodule which represents restriction of scalars along
`f : A ⟶ B` by relative tensor product. -/
@[stacks 09LD "restriction-of-scalars differential graded bimodule"]
def restriction (f : CochainDGAlgebra.Hom A B) :
    DifferentialGradedBimodule.{u, max a b, max a b, a} B A :=
  (restrictionAction f).toBimodule

/-- The left action on the restriction bimodule is regular multiplication in `B`. -/
@[simp 1100, stacks 09LD "restriction-of-scalars action formula"]
theorem restriction_leftMul (f : CochainDGAlgebra.Hom A B) (i p : ℤ)
    (b : B.X i) (x : B.X p) :
    (restriction f).leftMul i p b x = B.mul i p b x := by
  change (restrictionAction f).toBimodule.toLeftModule.smul i p _ _ = _
  have hh := changeOfRings_left_smul_heq
    (M := (restrictionAction f).toBimodule.toLeftModule)
    (N := (restrictionAction f).toLeftModule)
    (LeftAction.toBimodule_toLeftModule (restrictionAction f))
  have h : (restrictionAction f).toBimodule.toLeftModule.smul =
      (restrictionAction f).toLeftModule.smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i p b x) h

/-- The right module underlying the restriction bimodule is the regular target module with
scalars restricted along `f`. -/
@[simp, stacks 09LD "restriction-of-scalars right-module formula"]
theorem restriction_toRightModule (f : CochainDGAlgebra.Hom A B) :
    (restriction f).toRightModule = f.restrictModule B.regularModule := by
  exact LeftAction.toBimodule_toRightModule (restrictionAction f)

/-- The complex underlying a restriction bimodule is the target DGA complex. -/
@[simp, stacks 09LD "restriction-of-scalars complex formula"]
theorem restriction_toCochainComplex (f : CochainDGAlgebra.Hom A B) :
    (restriction f).toCochainComplex = B.toCochainComplex := by
  exact B.regularModule_toCochainComplex

private theorem restriction_rightMul (f : CochainDGAlgebra.Hom A B)
    (i j : ℤ) (x : B.X i) (y : A.X j) :
    (restriction f).rightMul i j x y = B.mul i j x (f j y) := by
  have hh := changeOfRings_right_smul_heq
    (M := (restriction f).toRightModule) (N := f.restrictModule B.regularModule)
    (restriction_toRightModule f)
  have h : (restriction f).toRightModule.smul =
      (f.restrictModule B.regularModule).smul := eq_of_heq hh
  exact congrArg (fun m ↦ m i j x y) h

end MaxTarget

section SameCarrier

variable {A B : CochainDGAlgebra.{u, v} R}

/-- Evaluate a homogeneous right-`B`-linear map from the extension bimodule at `1 ∈ B`. -/
def evalOneValue (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ)
    (g : (internalHom (extension.{u, v, 0} f) P).X k) : (f.restrictModule P).X k :=
  cast (congrArg (fun n : ℤ ↦ (P.X n : Type v)) (zero_add k))
    (asGradedHom (extension.{u, v, 0} f) P g 0 B.one)

/-- Evaluation at one is linear in each homogeneous degree. -/
def evalOneLinear (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    (internalHom (extension.{u, v, 0} f) P).X k →ₗ[R] (f.restrictModule P).X k where
  toFun := evalOneValue f P k
  map_add' := by
    intro g h
    change cast _ (g.1 0 B.one + h.1 0 B.one) = _
    exact changeOfRings_cast_add P.X (zero_add k) _ _
  map_smul' := by
    intro r g
    change cast _ (r • g.1 0 B.one) = _
    exact changeOfRings_cast_smul P.X (zero_add k) r _

private theorem gradedHom_evalOne_formula (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ)
    (g : (internalHom (extension.{u, v, 0} f) P).X k) (n : ℤ) (b : B.X n) :
    (asGradedHom (extension.{u, v, 0} f) P g) n b =
      cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) (add_comm k n))
        (P.smul k n (evalOneValue f P k g) b) := by
  let g' := asGradedHom (extension.{u, v, 0} f) P g
  have hg := g'.property 0 n B.one b
  erw [extension_rightMul, changeOfRings_one_mul B n b] at hg
  erw [changeOfRings_map_cast (fun n b ↦ g' n b) (zero_add n).symm] at hg
  have ht := congrArg
    (cast (congrArg (fun t : ℤ ↦ (P.X t : Type v))
      (congrArg (fun t : ℤ ↦ t + k) (zero_add n)))) hg
  simp only [cast_cast, cast_eq] at ht
  change g' n b = cast _ (P.smul k n (cast _ (g' 0 B.one)) b)
  erw [changeOfRings_smul_cast_left P (zero_add k), cast_cast]
  exact ht

set_option maxHeartbeats 1600000 in
/-- Evaluation at one as a morphism of right differential graded `A`-modules. -/
def evalOne (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) :
    internalHom (extension.{u, v, 0} f) P ⟶ f.restrictModule P where
  hom := evalOneLinear f P
  comm_d := by
    intro k g
    let g' := asGradedHom (extension.{u, v, 0} f) P g
    change cast _ ((DifferentialGradedModule.gradedHomDifferential k g') 0 B.one) =
      P.d k (cast _ (g' 0 B.one))
    change cast _
      ((ModuleCat.castLinearMap
          (congrArg P.X (DifferentialGradedModule.gradedHom_differential_left_index 0 k))
          ((P.d (0 + k)).comp (g' 0)) -
        (k.negOnePow : R) • ModuleCat.castLinearMap
          (congrArg P.X (DifferentialGradedModule.gradedHom_differential_right_index 0 k))
          ((g' (0 + 1)).comp ((extension.{u, v, 0} f).toRightModule.d 0))) B.one) = _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      changeOfRings_castLinearMap_apply]
    change cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) (zero_add (k + 1)))
      (cast (congrArg (fun t : ℤ ↦ (P.X t : Type v))
        (DifferentialGradedModule.gradedHom_differential_left_index 0 k))
          (P.d (0 + k) (g' 0 B.one)) -
        (k.negOnePow : R) • cast (congrArg (fun t : ℤ ↦ (P.X t : Type v))
          (DifferentialGradedModule.gradedHom_differential_right_index 0 k))
            (g' 1 (B.d 0 B.one))) = _
    rw [B.d_one_eq_zero, map_zero]
    erw [changeOfRings_cast_zero P.X
        (DifferentialGradedModule.gradedHom_differential_right_index 0 k),
      smul_zero, sub_zero,
      changeOfRings_map_cast (fun n x ↦ P.d n x) (zero_add k), cast_cast]
  comm_smul := by
    intro k i g a
    let g' := asGradedHom (extension.{u, v, 0} f) P g
    change cast _ (asGradedHom (extension.{u, v, 0} f) P
        ((internalHom (extension.{u, v, 0} f) P).smul k i g a) 0 B.one) =
      P.smul k i (evalOneValue f P k g) (f i a)
    erw [internalHom_smul_apply (extension.{u, v, 0} f) P k i 0 g' a B.one,
      extension_leftMul f i 0 a B.one,
      changeOfRings_mul_one B i (f i a),
      changeOfRings_map_cast (fun n b ↦ g' n b) (add_zero i).symm,
      gradedHom_evalOne_formula f P k g i (f i a)]
    simp only [cast_cast, cast_eq]

/-- A homogeneous element defines a homogeneous right-`B`-linear map from `B` by right
multiplication. -/
def fromValueGradedHom (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ)
    (x : (f.restrictModule P).X k) :
    DifferentialGradedModule.GradedHom B (extension.{u, v, 0} f).toRightModule P k :=
  ⟨fun n ↦
      { toFun := fun b ↦
          cast (congrArg (fun i : ℤ ↦ (P.X i : Type v)) (add_comm k n))
            (P.smul k n x b)
        map_add' := by
          intro b c
          erw [map_add]
          exact changeOfRings_cast_add P.X (add_comm k n) _ _
        map_smul' := by
          intro r b
          erw [map_smul]
          exact changeOfRings_cast_smul P.X (add_comm k n) r _ },
    by
      intro n m b c
      erw [extension_rightMul]
      change cast _ (P.smul k (n + m) x (B.mul n m b c)) =
        cast _ (P.smul (n + k) m
          (cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) (add_comm k n))
            (P.smul k n x b)) c)
      erw [P.smul_mul, changeOfRings_smul_cast_left P (add_comm k n)]
      simp only [cast_cast]⟩

/-- The right-multiplication construction is linear in the chosen homogeneous element. -/
def fromValueLinear (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    (f.restrictModule P).X k →ₗ[R] (internalHom (extension.{u, v, 0} f) P).X k where
  toFun := fromValueGradedHom f P k
  map_add' := by
    intro x y
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro b
    change cast _ (P.smul k n (x + y) b) = _
    erw [LinearMap.map_add, LinearMap.add_apply]
    exact changeOfRings_cast_add P.X (add_comm k n) _ _
  map_smul' := by
    intro r x
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro b
    change cast _ (P.smul k n (r • x) b) = _
    erw [LinearMap.map_smul, LinearMap.smul_apply]
    exact changeOfRings_cast_smul P.X (add_comm k n) r _

private theorem evalOne_fromValue (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) (x : (f.restrictModule P).X k) :
    evalOneLinear f P k (fromValueLinear f P k x) = x := by
  change cast _ (cast _ (P.smul k 0 x B.one)) = x
  have h := P.smul_one (1 : R) k x
  simp only [one_smul] at h
  erw [h]
  simp only [cast_cast, cast_eq]

private theorem evalOne_injective (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    Function.Injective (evalOneLinear f P k) := by
  intro g h e
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro b
  have hg := gradedHom_evalOne_formula f P k g n b
  have hh := gradedHom_evalOne_formula f P k h n b
  change evalOneValue f P k g = evalOneValue f P k h at e
  rw [hg, hh, e]

/-- Right multiplication as the inverse morphism to evaluation at one. -/
def fromValue (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) :
    f.restrictModule P ⟶ internalHom (extension.{u, v, 0} f) P where
  hom := fromValueLinear f P
  comm_d := by
    intro k x
    apply evalOne_injective f P (k + 1)
    have h := (evalOne f P).comm_d k (fromValueLinear f P k x)
    change evalOneLinear f P (k + 1)
        ((internalHom (extension.{u, v, 0} f) P).d k (fromValueLinear f P k x)) =
      P.d k (evalOneLinear f P k (fromValueLinear f P k x)) at h
    erw [evalOne_fromValue] at h
    erw [evalOne_fromValue]
    exact h.symm
  comm_smul := by
    intro k i x a
    apply evalOne_injective f P (k + i)
    have h := (evalOne f P).comm_smul k i (fromValueLinear f P k x) a
    change evalOneLinear f P (k + i)
        ((internalHom (extension.{u, v, 0} f) P).smul k i (fromValueLinear f P k x) a) =
      (f.restrictModule P).smul k i
        (evalOneLinear f P k (fromValueLinear f P k x)) a at h
    erw [evalOne_fromValue] at h
    erw [evalOne_fromValue]
    exact h.symm

/-- Example 22.33.6 (0BYX) (1): evaluation at `1 ∈ B` identifies internal Hom from the
extension bimodule with restriction of scalars. -/
@[stacks 0BYX "evaluation at one for a DGA homomorphism"]
def evalOneIso (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) :
    internalHom (extension.{u, v, 0} f) P ≅ f.restrictModule P where
  hom := evalOne f P
  inv := fromValue f P
  hom_inv_id := by
    apply changeOfRings_hom_ext
    intro k g
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro b
    exact (gradedHom_evalOne_formula f P k g n b).symm
  inv_hom_id := by
    apply changeOfRings_hom_ext
    intro k x
    change cast _ (cast _ (P.smul k 0 x B.one)) = x
    have h := P.smul_one (1 : R) k x
    simp only [one_smul] at h
    erw [h]
    simp only [cast_cast, cast_eq]

/-- Evaluation at one is the degree-zero value of the represented homogeneous map. -/
@[simp, stacks 0BYX "evaluation-at-one component formula"]
theorem evalOne_apply (f : CochainDGAlgebra.Hom A B)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ)
    (g : (internalHom (extension.{u, v, 0} f) P).X k) :
    (evalOne f P).hom k g = evalOneValue f P k g := by
  rfl

/-- Evaluation at one is natural on homotopy categories. -/
@[stacks 0BYX "evaluation-at-one homotopy component"]
def evalOneMapKIsoApp (f : CochainDGAlgebra.Hom A B)
    (P : K R (DifferentialGradedModule.{u, v} B)) :
    ((internalHomDgFunctor (extension.{u, v, 0} f)).mapK).obj P ≅
      (f.restrictDgFunctor.mapK).obj P :=
  (DifferentialGradedModule.toK A).mapIso (evalOneIso f P.obj)

private theorem evalOneValue_postcomp (f : CochainDGAlgebra.Hom A B)
    {P Q : DifferentialGradedModule.{u, v} B}
    (g : DifferentialGradedModule.GradedHom B P Q 0) (n : ℤ)
    (x : DifferentialGradedModule.GradedHom B (extension.{u, v, 0} f).toRightModule P n) :
    evalOneValue f Q (n + 0) (internalHomMap (extension.{u, v, 0} f) g n x) =
      g n (evalOneValue f P n x) := by
  change cast _ ((DifferentialGradedModule.gradedHomComp g x).1 0 B.one) =
    g n (cast _ (x.1 0 B.one))
  erw [DifferentialGradedModule.gradedHomComp_apply,
    changeOfRings_castLinearMap_apply]
  simp only [LinearMap.comp_apply]
  erw [changeOfRings_map_cast (fun n z ↦ g n z) (zero_add n)]
  simp only [cast_cast]

/-- Evaluation at one is natural on homotopy categories. -/
@[stacks 0BYX "evaluation at one on homotopy categories"]
def evalOneMapKIso (f : CochainDGAlgebra.Hom A B) :
    (internalHomDgFunctor (extension.{u, v, 0} f)).mapK ≅ f.restrictDgFunctor.mapK :=
  NatIso.ofComponents
    (evalOneMapKIsoApp f)
    (by
      intro P Q g
      refine Quotient.inductionOn g ?_
      intro g
      change (CompHom.comp
        (DgFunctor.mapCompHom (internalHomDgFunctor (extension.{u, v, 0} f)) g)
        (DifferentialGradedModule.homToCompHom (evalOne f Q.obj))).toHomotopyClass =
          (CompHom.comp (DifferentialGradedModule.homToCompHom (evalOne f P.obj))
            (DgFunctor.mapCompHom f.restrictDgFunctor g)).toHomotopyClass
      apply congrArg CompHom.toHomotopyClass
      apply Subtype.ext
      change DifferentialGradedModule.gradedHomComp
        (DifferentialGradedModule.homToCompHom (evalOne f Q.obj)).val
        (internalHomMap (extension.{u, v, 0} f) g.val) =
          DifferentialGradedModule.gradedHomComp (f.restrictGradedHom g.val)
            (DifferentialGradedModule.homToCompHom (evalOne f P.obj)).val
      apply Subtype.ext
      funext n
      apply LinearMap.ext
      intro x
      dsimp only [DifferentialGradedModule.gradedHomComp,
        DifferentialGradedModule.homToCompHom]
      simp only [changeOfRings_castLinearMap_apply, LinearMap.comp_apply]
      change cast _ (cast _ (evalOneValue f Q.obj (n + 0)
        (internalHomMap (extension.{u, v, 0} f) g.val n x))) =
          cast _ (g.val (n + 0) (cast _ (evalOneValue f P.obj n x)))
      erw [evalOneValue_postcomp f g.val n x,
        changeOfRings_map_cast (fun n z ↦ g.val n z) (add_zero n).symm]
      simp only [cast_cast]
      rfl)

/-- The forward component of evaluation at one is the pointwise evaluation isomorphism. -/
@[simp, stacks 0BYX "forward evaluation-at-one homotopy component"]
theorem evalOneMapKIso_hom_app (f : CochainDGAlgebra.Hom A B)
    (P : K R (DifferentialGradedModule.{u, v} B)) :
    (evalOneMapKIso f).hom.app P = Iso.hom (evalOneMapKIsoApp f P) := by
  rfl

/-- The inverse component of evaluation at one is the pointwise inverse isomorphism. -/
@[simp, stacks 0BYX "inverse evaluation-at-one homotopy component"]
theorem evalOneMapKIso_inv_app (f : CochainDGAlgebra.Hom A B)
    (P : K R (DifferentialGradedModule.{u, v} B)) :
    (evalOneMapKIso f).inv.app P = Iso.inv (evalOneMapKIsoApp f P) := by
  rfl

/-- The left module underlying the restriction bimodule is the regular left `B`-module. -/
def restrictionLeftIso (f : CochainDGAlgebra.Hom A B) :
    (restriction.{u, v, 0} f).toLeftModule ≅ B.leftRegularModule where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by
        intro n x
        rfl
      comm_smul := by
        intro i p b x
        exact restriction_leftMul f i p b x }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by
        intro n x
        rfl
      comm_smul := by
        intro i p b x
        exact (restriction_leftMul f i p b x).symm }
  hom_inv_id := by
    apply changeOfRings_left_hom_ext
    intro n x
    rfl
  inv_hom_id := by
    apply changeOfRings_left_hom_ext
    intro n x
    rfl

/-- Evaluation of `M ⊗_B {}_B B_A` by the right `B`-action, before repackaging the target
as a restricted right `A`-module. -/
def restrictionTensorEvaluationComplex (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) :
    DifferentialGradedModule.TensorProduct.complex M (restriction.{u, v, 0} f).toLeftModule ⟶
      M.toCochainComplex :=
  DifferentialGradedModule.TensorProduct.mapLeft M (restrictionLeftIso f).hom ≫
    DifferentialGradedModule.TensorProduct.rightRegularEvaluation M

/-- Insert `1 ∈ B` in the second factor of `M ⊗_B {}_B B_A`. -/
def restrictionTensorCoevaluationComplex (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) :
    M.toCochainComplex ⟶
      DifferentialGradedModule.TensorProduct.complex M (restriction.{u, v, 0} f).toLeftModule :=
  DifferentialGradedModule.TensorProduct.rightRegularCoevaluation M ≫
    DifferentialGradedModule.TensorProduct.mapLeft M (restrictionLeftIso f).inv

private theorem restrictionTensorEvaluationComplex_tmul (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) (p q : ℤ) (x : M.X p) (b : B.X q) :
    ((restrictionTensorEvaluationComplex f M).f (p + q)).hom
        (Tensor.tmul M (restriction.{u, v, 0} f) x b) = M.smul p q x b := by
  change ((DifferentialGradedModule.TensorProduct.rightRegularEvaluation M).f (p + q)).hom
    (((DifferentialGradedModule.TensorProduct.mapLeft M (restrictionLeftIso f).hom).f
      (p + q)).hom (DifferentialGradedModule.TensorProduct.tmul M _ x b)) = _
  erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul]
  exact DifferentialGradedModule.TensorProduct.rightRegularTensorIso_hom_tmul M p q x b

private theorem restrictionTensorComplex_eval_coeval (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) (n : ℤ) (x : M.X n) :
    ((restrictionTensorEvaluationComplex f M).f n).hom
      (((restrictionTensorCoevaluationComplex f M).f n).hom x) = x := by
  let e := (DifferentialGradedModule.TensorProduct.leftModuleFunctor M).mapIso
    (restrictionLeftIso f) ≪≫ DifferentialGradedModule.TensorProduct.rightRegularTensorIso M
  exact congrArg (fun g : M.toCochainComplex ⟶ M.toCochainComplex ↦ (g.f n).hom x)
    e.inv_hom_id

private theorem restrictionTensorComplex_coeval_eval (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) (n : ℤ)
    (x : (Tensor.obj M (restriction.{u, v, 0} f)).X n) :
    ((restrictionTensorCoevaluationComplex f M).f n).hom
      (((restrictionTensorEvaluationComplex f M).f n).hom x) = x := by
  let e := (DifferentialGradedModule.TensorProduct.leftModuleFunctor M).mapIso
    (restrictionLeftIso f) ≪≫ DifferentialGradedModule.TensorProduct.rightRegularTensorIso M
  exact congrArg (fun g : DifferentialGradedModule.TensorProduct.complex M
      (restriction.{u, v, 0} f).toLeftModule ⟶ DifferentialGradedModule.TensorProduct.complex M
      (restriction.{u, v, 0} f).toLeftModule ↦ (g.f n).hom x) e.hom_inv_id

private theorem restrictionTensorEvaluationComplex_injective (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) (n : ℤ) :
    Function.Injective (((restrictionTensorEvaluationComplex f M).f n).hom) := by
  intro x y h
  exact (restrictionTensorComplex_coeval_eval f M n x).symm.trans
    ((congrArg (fun z ↦ ((restrictionTensorCoevaluationComplex f M).f n).hom z) h).trans
      (restrictionTensorComplex_coeval_eval f M n y))

set_option maxHeartbeats 800000 in
/-- Evaluation of the restriction bimodule tensor product as a right DG `A`-module map. -/
def restrictionTensorEvaluation (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) :
    Tensor.obj M (restriction.{u, v, 0} f) ⟶ f.restrictModule M where
  hom n := ((restrictionTensorEvaluationComplex f M).f n).hom
  comm_d := by
    intro n x
    have h := congrArg (fun g ↦ ModuleCat.Hom.hom g x)
      ((restrictionTensorEvaluationComplex f M).comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      DifferentialGradedModule.toCochainComplex_d,
      DifferentialGradedModule.TensorProduct.complex_d] at h
    exact h.symm
  comm_smul := by
    intro n i z a
    have he :
        (((restrictionTensorEvaluationComplex f M).f (n + i)).hom).comp
            ((Tensor.rightMul M (restriction.{u, v, 0} f) n i).flip a) =
          ((M.smul n i).flip (f i a)).comp
            (((restrictionTensorEvaluationComplex f M).f n).hom) := by
      apply Tensor.family_hom_ext M (restriction.{u, v, 0} f) n
      intro p q hpq x b
      subst n
      change ((restrictionTensorEvaluationComplex f M).f ((p + q) + i)).hom
          (Tensor.rightMul M (restriction.{u, v, 0} f) (p + q) i
            (Tensor.tmul M (restriction.{u, v, 0} f) x b) a) =
        M.smul (p + q) i
          (((restrictionTensorEvaluationComplex f M).f (p + q)).hom
            (Tensor.tmul M (restriction.{u, v, 0} f) x b)) (f i a)
      erw [Tensor.rightMul_tmul M (restriction.{u, v, 0} f) p q i x b a,
        changeOfRings_map_cast (fun n z ↦ ((restrictionTensorEvaluationComplex f M).f n).hom z)
          (Tensor.rightDegree p q (p + q) i rfl),
        restrictionTensorEvaluationComplex_tmul f M p (q + i) x
          ((restriction.{u, v, 0} f).rightMul q i b a),
        restrictionTensorEvaluationComplex_tmul f M p q x b,
        restriction_rightMul f q i b a, M.smul_mul p q i x b (f i a), cast_cast]
      simp only [cast_eq]
    exact LinearMap.congr_fun he z

set_option maxHeartbeats 800000 in
/-- Unit insertion into the restriction bimodule tensor product as a right DG `A`-module map. -/
def restrictionTensorCoevaluation (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) :
    f.restrictModule M ⟶ Tensor.obj M (restriction.{u, v, 0} f) where
  hom n := ((restrictionTensorCoevaluationComplex f M).f n).hom
  comm_d := by
    intro n x
    have h := congrArg (fun g ↦ ModuleCat.Hom.hom g x)
      ((restrictionTensorCoevaluationComplex f M).comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      DifferentialGradedModule.toCochainComplex_d,
      DifferentialGradedModule.TensorProduct.complex_d] at h
    exact h.symm
  comm_smul := by
    intro n i x a
    apply restrictionTensorEvaluationComplex_injective f M (n + i)
    have h := (restrictionTensorEvaluation f M).comm_smul n i
      (((restrictionTensorCoevaluationComplex f M).f n).hom x) a
    change ((restrictionTensorEvaluationComplex f M).f (n + i)).hom
        ((Tensor.obj M (restriction.{u, v, 0} f)).smul n i
          (((restrictionTensorCoevaluationComplex f M).f n).hom x) a) =
      (f.restrictModule M).smul n i
        (((restrictionTensorEvaluationComplex f M).f n).hom
          (((restrictionTensorCoevaluationComplex f M).f n).hom x)) a at h
    erw [restrictionTensorComplex_eval_coeval f M n x] at h
    erw [restrictionTensorComplex_eval_coeval f M (n + i)
      ((f.restrictModule M).smul n i x a)]
    exact h.symm

/-- Example 22.33.6 (0BYX) (4): restriction of scalars is tensoring with the canonical
`(B, A)`-bimodule `{}_B B_A`. -/
@[stacks 0BYX "restriction of scalars as tensoring with the regular bimodule"]
def restrictionTensorIso (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) :
    Tensor.obj M (restriction.{u, v, 0} f) ≅ f.restrictModule M where
  hom := restrictionTensorEvaluation f M
  inv := restrictionTensorCoevaluation f M
  hom_inv_id := by
    apply changeOfRings_hom_ext
    intro n x
    let e := (DifferentialGradedModule.TensorProduct.leftModuleFunctor M).mapIso
      (restrictionLeftIso f) ≪≫ DifferentialGradedModule.TensorProduct.rightRegularTensorIso M
    have h := congrArg (fun g : DifferentialGradedModule.TensorProduct.complex M (restriction.{u, v, 0} f).toLeftModule ⟶
        DifferentialGradedModule.TensorProduct.complex M (restriction.{u, v, 0} f).toLeftModule ↦ (g.f n).hom x) e.hom_inv_id
    exact h
  inv_hom_id := by
    apply changeOfRings_hom_ext
    intro n x
    let e := (DifferentialGradedModule.TensorProduct.leftModuleFunctor M).mapIso
      (restrictionLeftIso f) ≪≫ DifferentialGradedModule.TensorProduct.rightRegularTensorIso M
    have h := congrArg (fun g : M.toCochainComplex ⟶
        M.toCochainComplex ↦ (g.f n).hom x) e.inv_hom_id
    exact h

/-- Restriction-tensor evaluation sends a pure tensor to the right module action. -/
@[stacks 0BYX "restriction-tensor evaluation on pure tensors"]
theorem restrictionTensorEvaluation_tmul (f : CochainDGAlgebra.Hom A B)
    (M : DifferentialGradedModule.{u, v} B) (p q : ℤ)
    (x : M.X p) (b : B.X q) :
    (restrictionTensorEvaluation f M).hom (p + q)
        (Tensor.tmul M (restriction.{u, v, 0} f) x b) = M.smul p q x b  := by
  change ((DifferentialGradedModule.TensorProduct.rightRegularEvaluation M).f (p + q)).hom
    (((DifferentialGradedModule.TensorProduct.mapLeft M (restrictionLeftIso f).hom).f
      (p + q)).hom (DifferentialGradedModule.TensorProduct.tmul M _ x b)) = _
  erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul]
  exact DifferentialGradedModule.TensorProduct.rightRegularTensorIso_hom_tmul M p q x b

/-- The tensor presentation of restriction is natural on homotopy categories. -/
@[stacks 0BYX "restriction-tensor homotopy component"]
def restrictionTensorMapKIsoApp (f : CochainDGAlgebra.Hom A B)
    (M : K R (DifferentialGradedModule.{u, v} B)) :
    ((Tensor.dgFunctor (restriction.{u, v, 0} f)).mapK).obj M ≅
      (f.restrictDgFunctor.mapK).obj M :=
  (DifferentialGradedModule.toK A).mapIso (restrictionTensorIso f M.obj)

/-- The tensor presentation of restriction is natural on homotopy categories. -/
@[stacks 0BYX "restriction tensor presentation on homotopy categories"]
def restrictionTensorMapKIso (f : CochainDGAlgebra.Hom A B) :
    (Tensor.dgFunctor (restriction.{u, v, 0} f)).mapK ≅ f.restrictDgFunctor.mapK :=
  NatIso.ofComponents
    (restrictionTensorMapKIsoApp f)
    (by
      intro M M' g
      refine Quotient.inductionOn g ?_
      intro g
      change (CompHom.comp
        (DgFunctor.mapCompHom (Tensor.dgFunctor (restriction.{u, v, 0} f)) g)
        (DifferentialGradedModule.homToCompHom
          (restrictionTensorEvaluation f M'.obj))).toHomotopyClass =
          (CompHom.comp
            (DifferentialGradedModule.homToCompHom (restrictionTensorEvaluation f M.obj))
            (DgFunctor.mapCompHom f.restrictDgFunctor g)).toHomotopyClass
      apply congrArg CompHom.toHomotopyClass
      apply Subtype.ext
      apply Subtype.ext
      funext n
      apply Tensor.family_hom_ext M.obj (restriction.{u, v, 0} f) n
      intro p q hpq x b
      subst n
      change (DifferentialGradedModule.gradedHomComp
        (DifferentialGradedModule.homToCompHom
          (restrictionTensorEvaluation f M'.obj)).val
        (Tensor.map (restriction.{u, v, 0} f) g.val)) (p + q)
          (Tensor.tmul M.obj (restriction.{u, v, 0} f) x b) =
        (DifferentialGradedModule.gradedHomComp
          (f.restrictGradedHom g.val)
          (DifferentialGradedModule.homToCompHom
            (restrictionTensorEvaluation f M.obj)).val) (p + q)
              (Tensor.tmul M.obj (restriction.{u, v, 0} f) x b)
      dsimp only [DifferentialGradedModule.gradedHomComp]
      simp only [changeOfRings_castLinearMap_apply, LinearMap.comp_apply]
      erw [Tensor.map_tmul]
      simp only [DifferentialGradedModule.homToCompHom,
        changeOfRings_castLinearMap_apply]
      erw [changeOfRings_map_cast
        (fun n z ↦ (restrictionTensorEvaluation f M'.obj).hom n z)
        (Tensor.mapDegree p q (p + q) 0 rfl),
        restrictionTensorEvaluation_tmul f M'.obj (p + 0) q (g.val p x) b,
        restrictionTensorEvaluation_tmul f M.obj p q x b]
      change cast _ (cast _ (cast _ (M'.obj.smul (p + 0) q (g.val p x) b))) =
        cast _ (g.val (p + q + 0) (cast _ (M.obj.smul p q x b)))
      erw [changeOfRings_map_cast (fun n z ↦ g.val n z) (add_zero (p + q)).symm]
      erw [g.val.property p q x b]
      simp only [cast_cast]
      rfl)

/-- The forward component of the restriction-tensor presentation is pointwise evaluation. -/
@[simp, stacks 0BYX "forward restriction-tensor homotopy component"]
theorem restrictionTensorMapKIso_hom_app (f : CochainDGAlgebra.Hom A B)
    (M : K R (DifferentialGradedModule.{u, v} B)) :
    (restrictionTensorMapKIso f).hom.app M =
      Iso.hom (restrictionTensorMapKIsoApp f M) := by
  rfl

/-- The inverse component of the restriction-tensor presentation is pointwise coevaluation. -/
@[simp, stacks 0BYX "inverse restriction-tensor homotopy component"]
theorem restrictionTensorMapKIso_inv_app (f : CochainDGAlgebra.Hom A B)
    (M : K R (DifferentialGradedModule.{u, v} B)) :
    (restrictionTensorMapKIso f).inv.app M =
      Iso.inv (restrictionTensorMapKIsoApp f M) := by
  rfl

end SameCarrier

end DifferentialGradedBimodule.ChangeOfRings
