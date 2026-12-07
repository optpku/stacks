module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Induced
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.FunctorCategory
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.GradedHom

/-!
# Categorical Shifts of Differential Graded Modules

This leaf promotes the explicit integer shift of right differential graded modules to coherent
shift functors.  It then transports those shifts to closed degree-zero morphisms and to the DG
homotopy category.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Shift

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

private theorem hom_family_ext {M N : DifferentialGradedModule.{u, v} A}
    {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem cast_apply {M N N' : ModuleCat.{v} R} (h : N = N')
    (f : M →ₗ[R] N) (x : M) : ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

private theorem cast_comp {M N : ModuleCat.{v} R} (h : M = N) :
    (ModuleCat.castLinearMap h.symm LinearMap.id).comp
      (ModuleCat.castLinearMap h LinearMap.id) = LinearMap.id := by
  cases h
  rfl

private theorem cast_naturality {M N : ℤ → ModuleCat.{v} R}
    (f : ∀ n, M n →ₗ[R] N n) {i j : ℤ} (h : i = j) (x : M i) :
    cast (congrArg (fun n ↦ (N n : Type v)) h) (f i x) =
      f j (cast (congrArg (fun n ↦ (M n : Type v)) h) x) := by
  cases h
  rfl

private theorem eqToHom_apply {M N : DifferentialGradedModule.{u, v} A}
    (h : M = N) (n : ℤ) (x : M.X n) :
    (eqToHom h).hom n x =
      cast (congrArg (fun M : DifferentialGradedModule.{u, v} A ↦ (M.X n : Type v)) h) x := by
  cases h
  rfl

private theorem cast_map {X Y : ℤ → Type v} (f : ∀ n, X n → Y n)
    {i j : ℤ} (h : i = j) {T : Type v} (hi : Y i = T) (hj : Y j = T)
    (x : X i) : cast hi (f i x) = cast hj (f j (cast (congrArg X h) x)) := by
  cases h
  cases hi
  rfl

private theorem cast_apply₂ {P : ModuleCat.{w} R} {M : ModuleCat.{v} R}
    (N : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (f : M →ₗ[R] P →ₗ[R] N i) (x : M) (a : P) :
    ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (P →ₗ[R] N n)) h) f x a =
      cast (congrArg (fun n ↦ (N n : Type v)) h) (f x a) := by
  cases h
  rfl

private theorem cast_linearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) : ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem cast_linearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) : ModuleCat.castLinearMap h (r • f) =
      r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

/-- Shifting by a fixed integer is an endofunctor on right differential graded modules. -/
def functor (A : CochainDGAlgebra R) (k : ℤ) :
    DifferentialGradedModule.{u, v} A ⥤ DifferentialGradedModule.{u, v} A where
  obj M := M[k]
  map f := shiftMap f k
  map_id M := by
    apply hom_family_ext
    rfl
  map_comp f g := by
    apply hom_family_ext
    rfl

/-- The shift functor uses the explicit shifted module on objects. -/
@[simp] theorem functor_obj (A : CochainDGAlgebra R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (functor.{u, v} A k).obj M = M[k] := rfl

/-- The shift functor uses the degreewise shifted map on morphisms. -/
@[simp] theorem functor_map (A : CochainDGAlgebra R)
    {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) (k : ℤ) :
    (functor.{u, v} A k).map f = shiftMap f k := rfl

/-- The component identifying the zero shift with the original differential graded module. -/
def zeroApp (M : DifferentialGradedModule.{u, v} A) : M[0] ≅ M where
  hom :=
    { hom := fun n ↦ ModuleCat.castLinearMap (congrArg M.X (add_zero n)) LinearMap.id
      comm_d n x := by
        change ModuleCat.castLinearMap (congrArg M.X (add_zero (n + 1))) LinearMap.id
          (ModuleCat.castLinearMap (congrArg M.X (shift_d_index n 0))
            (((0 : ℤ).negOnePow : R) • M.d (n + 0)) x) =
          M.d n (ModuleCat.castLinearMap (congrArg M.X (add_zero n)) LinearMap.id x)
        simp only [cast_apply, LinearMap.id_apply,
          Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, cast_cast]
        exact cast_map (fun n x ↦ M.d n x) (add_zero n) _ rfl x
      comm_smul p i x a := by
        change ModuleCat.castLinearMap (congrArg M.X (add_zero (p + i))) LinearMap.id
          (ModuleCat.castLinearMap
            (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n)) (shift_smul_index p i 0))
            (M.smul (p + 0) i) x a) =
          M.smul p i (ModuleCat.castLinearMap (congrArg M.X (add_zero p)) LinearMap.id x) a
        rw [cast_apply₂ M.X (shift_smul_index p i 0)]
        simp only [cast_apply, LinearMap.id_apply, cast_cast]
        exact cast_map (fun p x ↦ M.smul p i x a) (add_zero p) _ rfl x }
  inv :=
    { hom := fun n ↦ ModuleCat.castLinearMap (congrArg M.X (add_zero n).symm) LinearMap.id
      comm_d n x := by
        change ModuleCat.castLinearMap (congrArg M.X (add_zero (n + 1)).symm) LinearMap.id
          (M.d n x) =
          ModuleCat.castLinearMap (congrArg M.X (shift_d_index n 0))
            (((0 : ℤ).negOnePow : R) • M.d (n + 0))
            (ModuleCat.castLinearMap (congrArg M.X (add_zero n).symm) LinearMap.id x)
        simp only [cast_apply, LinearMap.id_apply,
          Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
        exact cast_map (fun n x ↦ M.d n x) (add_zero n).symm _ _ x
      comm_smul p i x a := by
        change ModuleCat.castLinearMap (congrArg M.X (add_zero (p + i)).symm) LinearMap.id
          (M.smul p i x a) =
          ModuleCat.castLinearMap
            (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n)) (shift_smul_index p i 0))
            (M.smul (p + 0) i)
            (ModuleCat.castLinearMap (congrArg M.X (add_zero p).symm) LinearMap.id x) a
        rw [cast_apply₂ M.X (shift_smul_index p i 0)]
        simp only [cast_apply, LinearMap.id_apply]
        exact cast_map (fun p x ↦ M.smul p i x a) (add_zero p).symm _ _ x }
  hom_inv_id := by
    apply hom_family_ext
    funext n
    exact cast_comp (congrArg M.X (add_zero n))
  inv_hom_id := by
    apply hom_family_ext
    funext n
    exact cast_comp (congrArg M.X (add_zero n).symm)

/-- The forward zero-shift comparison is degreewise transport along `n + 0 = n`. -/
@[simp] theorem zeroApp_hom_hom (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    (zeroApp M).hom.hom n =
      ModuleCat.castLinearMap (congrArg M.X (add_zero n)) LinearMap.id := rfl

/-- The inverse zero-shift comparison is degreewise transport along `n = n + 0`. -/
@[simp] theorem zeroApp_inv_hom (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    (zeroApp M).inv.hom n =
      ModuleCat.castLinearMap (congrArg M.X (add_zero n).symm) LinearMap.id := rfl

/-- The zero-shift comparison is natural in the differential graded module. -/
def zero (A : CochainDGAlgebra R) :
    functor.{u, v} A 0 ≅ Functor.id (DifferentialGradedModule.{u, v} A) :=
  NatIso.ofComponents zeroApp (fun {M N} f ↦ by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg N.X (add_zero n)) LinearMap.id (f.hom (n + 0) x) =
      f.hom n (ModuleCat.castLinearMap (congrArg M.X (add_zero n)) LinearMap.id x)
    simp only [cast_apply, LinearMap.id_apply]
    exact cast_naturality f.hom (add_zero n) x)

/-- Reindexing used to compare a single shift by `a + b` with successive shifts. -/
theorem addIndex (n a b : ℤ) : n + (a + b) = (n + b) + a := by
  omega

/-- The component comparing a shift by `a + b` with successive shifts by `a` and `b`. -/
def addApp (M : DifferentialGradedModule.{u, v} A) (a b : ℤ) :
    shift M (a + b) ≅ shift (shift M a) b where
  hom :=
    { hom := fun n ↦ ModuleCat.castLinearMap (congrArg M.X (addIndex n a b)) LinearMap.id
      comm_d n x := by
        change ModuleCat.castLinearMap (congrArg M.X (addIndex (n + 1) a b)) LinearMap.id
          (ModuleCat.castLinearMap (congrArg M.X (shift_d_index n (a + b)))
            (((a + b).negOnePow : R) • M.d (n + (a + b))) x) =
          ModuleCat.castLinearMap (congrArg (fun t ↦ M.X (t + a)) (shift_d_index n b))
            ((b.negOnePow : R) • ModuleCat.castLinearMap
              (congrArg M.X (shift_d_index (n + b) a))
              ((a.negOnePow : R) • M.d (n + b + a)))
            (ModuleCat.castLinearMap (congrArg M.X (addIndex n a b)) LinearMap.id x)
        simp only [cast_linearMap_smul, LinearMap.smul_apply, map_smul]
        simp only [cast_apply, LinearMap.id_apply, cast_cast]
        simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul]
        rw [smul_comm (b.negOnePow : R) (a.negOnePow : R)]
        exact congrArg (fun z ↦ (a.negOnePow : R) • (b.negOnePow : R) • z)
          (cast_map (fun n x ↦ M.d n x) (addIndex n a b) _ _ x)
      comm_smul p i x r := by
        change ModuleCat.castLinearMap (congrArg M.X (addIndex (p + i) a b)) LinearMap.id
          (ModuleCat.castLinearMap
            (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n))
              (shift_smul_index p i (a + b))) (M.smul (p + (a + b)) i) x r) =
          ModuleCat.castLinearMap
            (congrArg (fun t ↦ ModuleCat.of R (A.X i →ₗ[R] M.X (t + a)))
              (shift_smul_index p i b))
            (ModuleCat.castLinearMap
              (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n))
                (shift_smul_index (p + b) i a)) (M.smul (p + b + a) i))
            (ModuleCat.castLinearMap (congrArg M.X (addIndex p a b)) LinearMap.id x) r
        rw [cast_apply₂ M.X (shift_smul_index p i (a + b)),
          cast_apply₂ (fun t ↦ M.X (t + a)) (shift_smul_index p i b),
          cast_apply₂ M.X (shift_smul_index (p + b) i a)]
        simp only [cast_apply, LinearMap.id_apply, cast_cast]
        exact cast_map (fun p x ↦ M.smul p i x r) (addIndex p a b) _ _ x }
  inv :=
    { hom := fun n ↦ ModuleCat.castLinearMap (congrArg M.X (addIndex n a b).symm) LinearMap.id
      comm_d n x := by
        change ModuleCat.castLinearMap (congrArg M.X (addIndex (n + 1) a b).symm) LinearMap.id
          (ModuleCat.castLinearMap (congrArg (fun t ↦ M.X (t + a)) (shift_d_index n b))
            ((b.negOnePow : R) • ModuleCat.castLinearMap
              (congrArg M.X (shift_d_index (n + b) a))
              ((a.negOnePow : R) • M.d (n + b + a))) x) =
          ModuleCat.castLinearMap (congrArg M.X (shift_d_index n (a + b)))
            (((a + b).negOnePow : R) • M.d (n + (a + b)))
            (ModuleCat.castLinearMap (congrArg M.X (addIndex n a b).symm) LinearMap.id x)
        simp only [cast_linearMap_smul, LinearMap.smul_apply, map_smul]
        simp only [cast_apply, LinearMap.id_apply, cast_cast]
        simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul]
        rw [smul_comm (b.negOnePow : R) (a.negOnePow : R)]
        exact congrArg (fun z ↦ (a.negOnePow : R) • (b.negOnePow : R) • z)
          (cast_map (fun n x ↦ M.d n x) (addIndex n a b).symm _ _ x)
      comm_smul p i x r := by
        change ModuleCat.castLinearMap (congrArg M.X (addIndex (p + i) a b).symm) LinearMap.id
          (ModuleCat.castLinearMap
            (congrArg (fun t ↦ ModuleCat.of R (A.X i →ₗ[R] M.X (t + a)))
              (shift_smul_index p i b))
            (ModuleCat.castLinearMap
              (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n))
                (shift_smul_index (p + b) i a)) (M.smul (p + b + a) i)) x r) =
          ModuleCat.castLinearMap
            (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n))
              (shift_smul_index p i (a + b))) (M.smul (p + (a + b)) i)
            (ModuleCat.castLinearMap (congrArg M.X (addIndex p a b).symm) LinearMap.id x) r
        rw [cast_apply₂ (fun t ↦ M.X (t + a)) (shift_smul_index p i b),
          cast_apply₂ M.X (shift_smul_index (p + b) i a),
          cast_apply₂ M.X (shift_smul_index p i (a + b))]
        simp only [cast_apply, LinearMap.id_apply, cast_cast]
        exact cast_map (fun p x ↦ M.smul p i x r) (addIndex p a b).symm _ _ x }
  hom_inv_id := by
    apply hom_family_ext
    funext n
    exact cast_comp (congrArg M.X (addIndex n a b))
  inv_hom_id := by
    apply hom_family_ext
    funext n
    exact cast_comp (congrArg M.X (addIndex n a b).symm)

/-- The forward additive comparison is degreewise transport along `addIndex`. -/
@[simp] theorem addApp_hom_hom (M : DifferentialGradedModule.{u, v} A)
    (a b n : ℤ) :
    (addApp M a b).hom.hom n =
      ModuleCat.castLinearMap (congrArg M.X (addIndex n a b)) LinearMap.id := rfl

/-- The inverse additive comparison is degreewise transport along the reverse of `addIndex`. -/
@[simp] theorem addApp_inv_hom (M : DifferentialGradedModule.{u, v} A)
    (a b n : ℤ) :
    (addApp M a b).inv.hom n =
      ModuleCat.castLinearMap (congrArg M.X (addIndex n a b).symm) LinearMap.id := rfl

/-- The additive shift comparison is natural in the differential graded module. -/
def add (A : CochainDGAlgebra R) (a b : ℤ) :
    functor.{u, v} A (a + b) ≅ functor.{u, v} A a ⋙ functor.{u, v} A b :=
  NatIso.ofComponents (fun M ↦ addApp M a b) (fun f ↦ by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _ LinearMap.id (f.hom (n + (a + b)) x) =
      f.hom ((n + b) + a) (ModuleCat.castLinearMap _ LinearMap.id x)
    simp only [cast_apply, LinearMap.id_apply]
    exact cast_naturality f.hom (addIndex n a b) x)

/-- Coherent core data for integer shifts of right differential graded modules. -/
def core (A : CochainDGAlgebra R) :
    ShiftMkCore (DifferentialGradedModule.{u, v} A) ℤ where
  F := functor.{u, v} A
  zero := zero A
  add := add A
  assoc_hom_app a b c M := by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg M.X (addIndex (n + c) a b)) LinearMap.id
      (ModuleCat.castLinearMap (congrArg M.X (addIndex n (a + b) c)) LinearMap.id x) =
      ModuleCat.castLinearMap (congrArg (fun t ↦ M.X (t + a)) (addIndex n b c)) LinearMap.id
        (ModuleCat.castLinearMap (congrArg M.X (addIndex n a (b + c))) LinearMap.id
          ((eqToHom (congrArg (shift M) (add_assoc a b c))).hom n x))
    simp only [cast_apply, eqToHom_apply, LinearMap.id_apply, cast_cast]
  zero_add_hom_app a M := by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg M.X (addIndex n 0 a)) LinearMap.id x =
      ModuleCat.castLinearMap (congrArg M.X (add_zero (n + a)).symm) LinearMap.id
        ((eqToHom (congrArg (shift M) (zero_add a))).hom n x)
    simp only [cast_apply, eqToHom_apply, LinearMap.id_apply, cast_cast]
  add_zero_hom_app a M := by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap (congrArg M.X (addIndex n a 0)) LinearMap.id x =
      ModuleCat.castLinearMap (congrArg (fun t ↦ M.X (t + a)) (add_zero n).symm) LinearMap.id
        ((eqToHom (congrArg (shift M) (add_zero a))).hom n x)
    simp only [cast_apply, eqToHom_apply, LinearMap.id_apply, cast_cast]

/-- Right differential graded modules carry their canonical coherent integer shift. -/
@[implicit_reducible] instance hasShift (A : CochainDGAlgebra R) :
    HasShift (DifferentialGradedModule.{u, v} A) ℤ :=
  hasShiftMk (DifferentialGradedModule.{u, v} A) ℤ (core A)

/-- The abstract shift functor is the explicit differential graded module shift functor. -/
theorem shiftFunctor_eq (A : CochainDGAlgebra R) (k : ℤ) :
    CategoryTheory.shiftFunctor (DifferentialGradedModule.{u, v} A) k =
      functor.{u, v} A k := rfl

/-- Shifting a sum of right-DG-module morphisms is the sum of their shifts. -/
@[simp]
theorem shiftMap_add {M N : DifferentialGradedModule.{u, v} A}
    (f g : M ⟶ N) (k : ℤ) :
    shiftMap (f + g) k = shiftMap f k + shiftMap g k := by
  apply hom_family_ext
  rfl

/-- Shifting an `R`-multiple of a right-DG-module morphism preserves the scalar action. -/
@[simp]
theorem shiftMap_smul {M N : DifferentialGradedModule.{u, v} A}
    (r : R) (f : M ⟶ N) (k : ℤ) :
    shiftMap (r • f) k = r • shiftMap f k := by
  apply hom_family_ext
  rfl

/-- Every integer shift of differential graded modules is additive. -/
instance shiftFunctor_additive (A : CochainDGAlgebra R) (k : ℤ) :
    (CategoryTheory.shiftFunctor (DifferentialGradedModule.{u, v} A) k).Additive where
  map_add := by
    intro M N f g
    exact shiftMap_add f g k

/-- Every integer shift of differential graded modules is `R`-linear. -/
@[stacks 09JL "linearity of right-DG-module shifts"]
instance shiftFunctor_linear (A : CochainDGAlgebra R) (k : ℤ) :
    Functor.Linear R
      (CategoryTheory.shiftFunctor (DifferentialGradedModule.{u, v} A) k) where
  map_smul := fun f r ↦ shiftMap_smul r f k

private theorem castHom_sub {α : Sort _} {β : α → Sort _} [∀ a, Sub (β a)]
    {a b : α} (h : a = b) (x y : β a) :
    castHom h (x - y) = castHom h x - castHom h y := by
  cases h
  rfl

private theorem negOnePow_sq (k : ℤ) :
    ((-k).negOnePow : R) * ((-k).negOnePow : R) = 1 := by
  have hu : (-k).negOnePow * (-k).negOnePow = (1 : ℤˣ) := by
    rw [← Int.negOnePow_add]
    rw [show -k + -k = 2 * (-k) by omega, Int.negOnePow_two_mul]
  have hz : ((-k).negOnePow : ℤ) * ((-k).negOnePow : ℤ) = 1 := by
    exact congrArg Units.val hu
  have hs := congrArg (fun z : ℤ => (z : R)) hz
  simpa only [Int.cast_mul, Int.cast_one] using hs

private theorem conjugate_homotopy {C : Type v}
    [D : DifferentialGradedCategory R C]
    {X M N Y : C} (k : ℤ)
    (p : X ⟶[k] M) (q : N ⟶[-k] Y)
    (f g : M ⟶[0] N) (a : M ⟶[-1] N)
    (hp : D.d k p = 0) (hq : D.d (-k) q = 0)
    (ha : f - g = D.d (-1) a) :
    castHom (show (k + 0) + (-k) = 0 by omega) (D.comp q (D.comp f p)) -
      castHom (show (k + 0) + (-k) = 0 by omega) (D.comp q (D.comp g p)) =
      D.d (-1) (((-k).negOnePow : R) •
        castHom (show (k + (-1)) + (-k) = -1 by omega)
          (D.comp q (D.comp a p))) := by
  let h₀ : (k + 0) + (-k) = 0 := by omega
  let hneg : (k + (-1)) + (-k) = -1 := by omega
  have hs : ((-k).negOnePow : R) * ((-k).negOnePow : R) = 1 := negOnePow_sq k
  change castHom h₀ (D.comp q (D.comp f p)) -
      castHom h₀ (D.comp q (D.comp g p)) =
      D.d (-1) (((-k).negOnePow : R) • castHom hneg (D.comp q (D.comp a p)))
  rw [D.d_smul]
  rw [d_castHom]
  rw [← castHom_sub h₀]
  rw [← D.comp_sub_right]
  rw [← D.comp_sub_left]
  rw [ha]
  rw [D.d_comp]
  rw [D.d_comp]
  simp only [hq, hp, D.comp_zero_left, D.comp_zero_right, castHom_zero,
    smul_zero, zero_add, add_zero, castHom_trans]
  rw [← castHom_smul, ← castHom_smul, ← castHom_smul]
  rw [smul_smul, hs, one_smul]
  have hnorm :
      castHom h₀ (D.comp q (D.comp (D.d (-1) a) p)) =
        castHom (congrArg (fun n : ℤ => n + 1) hneg)
          (castHom (DifferentialGradedCategory.d_comp_right_index (k + (-1)) (-k))
            (D.comp q (castHom (DifferentialGradedCategory.d_comp_left_index k (-1))
              (D.comp (D.d (-1) a) p)))) := by
    rw [← DifferentialGradedCategory.comp_castHom_right
      (DifferentialGradedCategory.d_comp_left_index k (-1)) q
      (D.comp (D.d (-1) a) p)]
    rw [DifferentialGradedCategory.castHom_trans]
    rw [DifferentialGradedCategory.castHom_trans]
  exact hnorm

private theorem graded_cast_apply {L M : DifferentialGradedModule.{u, v} A}
    {i j : ℤ} (h : i = j) (f : GradedHom A L M i) (n : ℤ) (x : L.X n) :
    (castHom h f) n x =
      cast (congrArg (fun k ↦ (M.X (n + k) : Type v)) h) (f n x) := by
  cases h
  rfl

private def shiftCompHom {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (k : ℤ) : CompHom (M[k]) (N[k]) := by
  let D := DifferentialGradedModule.differentialGradedCategory A
  let p : GradedHom A (M[k]) M k := (DifferentialGradedModule.Shift.fromGradedHom M k).1
  let q : GradedHom A N (N[k]) (-k) := (DifferentialGradedModule.Shift.toGradedHom N k).1
  let h₀ : GradedHom A M N 0 := (DifferentialGradedModule.homToCompHom f).val
  let r := D.comp h₀ p
  let c := D.comp q r
  let hidx : (k + 0) + (-k) = 0 := by omega
  let c₀ : GradedHom A (M[k]) (N[k]) 0 := castHom hidx c
  have hp : D.d k p = 0 := by
    change gradedHomDifferential k p = 0
    exact (DifferentialGradedModule.Shift.fromGradedHom M k).property
  have hq : D.d (-k) q = 0 := by
    change gradedHomDifferential (-k) q = 0
    exact (DifferentialGradedModule.Shift.toGradedHom N k).property
  have hf : D.d 0 h₀ = 0 := by
    change gradedHomDifferential 0 h₀ = 0
    exact DifferentialGradedCategory.CompHom.closed
      (DifferentialGradedModule.homToCompHom f)
  have hr : D.d (k + 0) r = 0 := by
    dsimp [r]
    rw [D.d_comp]
    simp only [hf, hp, D.comp_zero_left, D.comp_zero_right, castHom_zero,
      Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, zero_add]
  have hc : D.d ((k + 0) + (-k)) c = 0 := by
    dsimp [c]
    rw [D.d_comp]
    simp only [hq, hr, D.comp_zero_left, D.comp_zero_right, castHom_zero,
      smul_zero, zero_add]
  refine ⟨c₀, ?_⟩
  change D.d 0 c₀ = 0
  dsimp [c₀]
  rw [d_castHom]
  rw [hc, castHom_zero]

private theorem shiftCompHom_val {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (k : ℤ) :
    (shiftCompHom f k).val =
      castHom (show (k + 0) + (-k) = 0 by omega)
        ((DifferentialGradedModule.differentialGradedCategory A).comp
          (DifferentialGradedModule.Shift.toGradedHom N k).1
          ((DifferentialGradedModule.differentialGradedCategory A).comp
            (DifferentialGradedModule.homToCompHom f).val
            (DifferentialGradedModule.Shift.fromGradedHom M k).1)) := by
  rfl

set_option maxHeartbeats 1000000 in
private theorem shiftCompHom_homotopic {M N : DifferentialGradedModule.{u, v} A}
    (f g : M ⟶ N) (k : ℤ) (a : GradedHom A M N (-1))
    (ha : (DifferentialGradedModule.homToCompHom f).val -
        (DifferentialGradedModule.homToCompHom g).val =
      (DifferentialGradedModule.differentialGradedCategory A).d (-1) a) :
    Homotopic (M[k]) (N[k]) (shiftCompHom f k) (shiftCompHom g k) := by
  let D := DifferentialGradedModule.differentialGradedCategory A
  let p : GradedHom A (M[k]) M k :=
    (DifferentialGradedModule.Shift.fromGradedHom M k).1
  let q : GradedHom A N (N[k]) (-k) :=
    (DifferentialGradedModule.Shift.toGradedHom N k).1
  have hp : D.d k p = 0 := by
    change gradedHomDifferential k p = 0
    exact (DifferentialGradedModule.Shift.fromGradedHom M k).property
  have hq : D.d (-k) q = 0 := by
    change gradedHomDifferential (-k) q = 0
    exact (DifferentialGradedModule.Shift.toGradedHom N k).property
  refine ⟨((-k).negOnePow : R) •
      castHom (show (k + (-1)) + (-k) = -1 by omega)
        (D.comp q (D.comp a p)), ?_⟩
  rw [shiftCompHom_val, shiftCompHom_val]
  exact conjugate_homotopy k p q
    (homToCompHom f).val (homToCompHom g).val a hp hq ha

private theorem shiftCompHom_eq {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (k : ℤ) :
    shiftCompHom f k =
      DifferentialGradedModule.homToCompHom (DifferentialGradedModule.shiftMap f k) := by
  apply DifferentialGradedCategory.CompHom.ext
  dsimp [shiftCompHom]
  apply gradedHom_ext
  intro n x
  rw [graded_cast_apply]
  simp [castHom, DifferentialGradedModule.gradedHomComp,
    DifferentialGradedModule.Shift.fromGradedHom_apply,
    DifferentialGradedModule.Shift.toGradedHom_apply,
    DifferentialGradedModule.homToCompHom_val_apply,
    DifferentialGradedModule.shift_map_hom,
    LinearMap.comp_apply, cast_apply]
  rfl

namespace Comp

/-- The explicit shift functor on the closed degree-zero category. -/
def functor (A : CochainDGAlgebra R) (k : ℤ) :
    DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) where
  obj M := ⟨M.obj[k]⟩
  map f := homToCompHom (shiftMap (compHomToHom f) k)
  map_id M := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _
      (ModuleCat.castLinearMap _
        (ModuleCat.castLinearMap _ LinearMap.id)) x =
      ModuleCat.castLinearMap _ LinearMap.id x
    simp only [cast_apply, LinearMap.id_apply, cast_cast]
  map_comp {M N P} f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _
      (ModuleCat.castLinearMap _ ((g.val.val (n + k + 0)).comp (f.val.val (n + k))))) x =
      ModuleCat.castLinearMap _
        ((ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _ (g.val.val (n + 0 + k)))).comp
          (ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _ (f.val.val (n + k))))) x
    simp only [cast_apply, LinearMap.comp_apply, cast_cast]
    exact cast_map (fun n x ↦ g.val.val n x)
      (show n + k + 0 = n + 0 + k by omega) _ _ (f.val.val (n + k) x)

/-- The closed-category shift retains the explicitly shifted underlying module. -/
@[simp] theorem functor_obj (A : CochainDGAlgebra R)
    (M : DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) (k : ℤ) :
    (functor.{u, v} A k).obj M = ⟨M.obj[k]⟩ := rfl

/-- The closed-category shift maps a representative through the module shift. -/
@[simp] theorem functor_map (A : CochainDGAlgebra R)
    {M N : DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)}
    (f : M ⟶ N) (k : ℤ) :
    (functor.{u, v} A k).map f = homToCompHom (shiftMap (compHomToHom f) k) := rfl

/-- The equivalence into closed degree-zero maps intertwines the explicit shifts. -/
def inducedIso (A : CochainDGAlgebra R) (k : ℤ) :
    toComp.{u, v} A ⋙ functor.{u, v} A k ≅
      Shift.functor.{u, v} A k ⋙ toComp.{u, v} A :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _
      (ModuleCat.castLinearMap _ (f.hom (n + k)))) x =
        ModuleCat.castLinearMap _ (f.hom (n + k)) x
    simp only [cast_apply, cast_cast])

/-- The closed degree-zero category inherits its integer shift from ordinary module maps. -/
@[implicit_reducible] instance hasShift (A : CochainDGAlgebra R) :
    HasShift (DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) ℤ :=
  HasShift.induced (toComp.{u, v} A) ℤ (functor.{u, v} A) (inducedIso.{u, v} A)

/-- The functor to closed degree-zero maps commutes with the induced integer shifts. -/
instance toCompCommShift (A : CochainDGAlgebra R) : (toComp.{u, v} A).CommShift ℤ :=
  Functor.CommShift.ofInduced
    (toComp.{u, v} A) ℤ (functor.{u, v} A) (inducedIso.{u, v} A)

/-- The abstract closed-category shift is the explicit closed shift functor. -/
theorem shiftFunctor_eq (A : CochainDGAlgebra R) (k : ℤ) :
    CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) k =
      functor.{u, v} A k := rfl

/-- Every integer shift on the closed degree-zero category is additive. -/
instance shiftFunctor_additive (A : CochainDGAlgebra R) (k : ℤ) :
    (CategoryTheory.shiftFunctor
      (DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) k).Additive where
  map_add := by
    intro M N f g
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _
      (f.val.val (n + k) + g.val.val (n + k))) =
      ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _ (f.val.val (n + k))) +
        ModuleCat.castLinearMap _ (ModuleCat.castLinearMap _ (g.val.val (n + k)))
    simp only [cast_linearMap_add]

/-- Every integer shift on the closed degree-zero category is `R`-linear. -/
@[stacks 09JL "linearity of closed right-DG-module shifts"]
instance shiftFunctor_linear (A : CochainDGAlgebra R) (k : ℤ) :
    Functor.Linear R
      (CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) k) where
  map_smul {M N} f r := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    let h₁ := congrArg N.obj.X (add_zero (n + k))
    let h₂ := congrArg (fun n ↦ N.obj.X (n + k)) (add_zero n).symm
    change ModuleCat.castLinearMap h₂ (ModuleCat.castLinearMap h₁
      (r • f.val.val (n + k))) =
      r • ModuleCat.castLinearMap h₂ (ModuleCat.castLinearMap h₁ (f.val.val (n + k)))
    simp only [cast_linearMap_smul]

end Comp

namespace K

/-- Shifting a closed representative respects DG homotopy. -/
theorem map_sound {M N : DifferentialGradedModule.{u, v} A}
    {f g : CompHom M N} (k : ℤ) (h : Homotopic M N f g) :
    (homToCompHom (shiftMap (compHomToHom f) k)).toHomotopyClass =
      (homToCompHom (shiftMap (compHomToHom g) k)).toHomotopyClass := by
  let f₀ : M ⟶ N := compHomToHom f
  let g₀ : M ⟶ N := compHomToHom g
  let F₀ : CompHom M N := homToCompHom f₀
  let G₀ : CompHom M N := homToCompHom g₀
  have hf : F₀ = f := by
    change (DifferentialGradedModule.Hom.compEquiv M N)
        ((DifferentialGradedModule.Hom.compEquiv M N).symm f) = f
    exact (DifferentialGradedModule.Hom.compEquiv M N).right_inv f
  have hg : G₀ = g := by
    change (DifferentialGradedModule.Hom.compEquiv M N)
        ((DifferentialGradedModule.Hom.compEquiv M N).symm g) = g
    exact (DifferentialGradedModule.Hom.compEquiv M N).right_inv g
  have h' : Homotopic M N F₀ G₀ := by
    rw [hf, hg]
    exact h
  obtain ⟨a, ha⟩ := h'
  have hs := shiftCompHom_homotopic f₀ g₀ k a ha
  have hc := DifferentialGradedCategory.CompHom.toHomotopyClass_eq_of_homotopic hs
  rw [shiftCompHom_eq f₀ k, shiftCompHom_eq g₀ k] at hc
  exact hc

/-- Shift a morphism in the DG homotopy category by shifting a closed representative. -/
def map {M N : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)}
    (f : M ⟶ N) (k : ℤ) :
    (⟨M.obj[k]⟩ : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) ⟶
      (⟨N.obj[k]⟩ : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) :=
  Quotient.lift
    (fun g : CompHom M.obj N.obj ↦
      (homToCompHom (shiftMap (compHomToHom g) k)).toHomotopyClass)
    (fun _ _ h ↦ map_sound k h) f

/-- The explicit shift functor on the DG homotopy category. -/
def functor (A : CochainDGAlgebra R) (k : ℤ) :
    DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A) where
  obj M := ⟨M.obj[k]⟩
  map f := map f k
  map_id M := by
    exact congrArg CompHom.toHomotopyClass
      ((Comp.functor.{u, v} A k).map_id (⟨M.obj⟩))
  map_comp {M N P} f g := by
    refine Quotient.inductionOn₂ f g ?_
    intro f g
    exact congrArg CompHom.toHomotopyClass
      ((Comp.functor.{u, v} A k).map_comp
        (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) (Z := ⟨P.obj⟩) f g)

/-- The homotopy-category shift retains the explicitly shifted underlying module. -/
@[simp] theorem functor_obj (A : CochainDGAlgebra R)
    (M : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) (k : ℤ) :
    (functor.{u, v} A k).obj M = ⟨M.obj[k]⟩ := rfl

/-- The homotopy-category shift of a represented map is represented by the shifted map. -/
@[simp] theorem map_rep (A : CochainDGAlgebra R)
    {M N : DifferentialGradedModule.{u, v} A} (f : CompHom M N) (k : ℤ) :
    map f.toHomotopyClass k =
      (homToCompHom (shiftMap (compHomToHom f) k)).toHomotopyClass := rfl

/-- The quotient functor intertwines the explicit shifts. -/
def inducedIso (A : CochainDGAlgebra R) (k : ℤ) :
    (DifferentialGradedCategory.Comp.inKFunctor :
        DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
          DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) ⋙
        functor.{u, v} A k ≅
      CategoryTheory.shiftFunctor
          (DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A)) k ⋙
        (DifferentialGradedCategory.Comp.inKFunctor :
          DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
            DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl)

/-- The DG homotopy category inherits its integer shift from closed maps. -/
@[implicit_reducible] instance hasShift (A : CochainDGAlgebra R) :
    HasShift (DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) ℤ :=
  HasShift.induced
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
        DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A))
    ℤ (functor.{u, v} A) (inducedIso.{u, v} A)

/-- The quotient functor to the DG homotopy category commutes with integer shifts. -/
instance inKFunctorCommShift (A : CochainDGAlgebra R) :
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
        DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)).CommShift ℤ :=
  Functor.CommShift.ofInduced
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
        DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A))
    ℤ (functor.{u, v} A) (inducedIso.{u, v} A)

/-- The abstract homotopy-category shift is the explicit quotient shift functor. -/
theorem shiftFunctor_eq (A : CochainDGAlgebra R) (k : ℤ) :
    CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) k =
      functor.{u, v} A k := rfl

/-- Every integer shift on the DG homotopy category is additive. -/
instance shiftFunctor_additive (A : CochainDGAlgebra R) (k : ℤ) :
    (CategoryTheory.shiftFunctor
      (DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) k).Additive where
  map_add := by
    letI : (Comp.functor.{u, v} A k).Additive := Comp.shiftFunctor_additive A k
    intro M N f g
    refine Quotient.inductionOn₂ f g ?_
    intro f g
    exact congrArg CompHom.toHomotopyClass
      ((Comp.functor.{u, v} A k).map_add (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) (f := f) (g := g))

/-- Every integer shift on the DG homotopy category is `R`-linear. -/
@[stacks 09JL "linearity of right-DG-module homotopy shifts"]
instance shiftFunctor_linear (A : CochainDGAlgebra R) (k : ℤ) :
    Functor.Linear R
      (CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) k) where
  map_smul {M N} f r := by
    letI : Functor.Linear R (Comp.functor.{u, v} A k) := Comp.shiftFunctor_linear A k
    refine Quotient.inductionOn f ?_
    intro f
    exact congrArg CompHom.toHomotopyClass
      ((Comp.functor.{u, v} A k).map_smul r (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) f)

end K

/-- The direct functor from differential graded modules to their DG homotopy category commutes
with the canonical integer shifts. -/
instance toKCommShift (A : CochainDGAlgebra R) : (toK.{u, v} A).CommShift ℤ :=
  Functor.CommShift.comp (toComp.{u, v} A)
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp R (DifferentialGradedModule.{u, v} A) ⥤
        DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A))

end DifferentialGradedModule.Shift
