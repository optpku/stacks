module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology.Multiplication

/-!
# Zeroth Cohomology Algebra of a Cochain DGA

The canonical Mathlib homology object in degree zero inherits the ordinary, generally
noncommutative, algebra structure of cohomology.  Multiplication is constructed from chosen cycle
representatives, while the public cycle-class formula records independence of that choice.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the cochain-DGA unit is zero. -/
theorem d_one_zero (A : CochainDGAlgebra.{u, v} R) :
    ((forget₂ (ModuleCat.{v} R) Ab).map (A.toCochainComplex.d 0 1)) A.one = 0 := by
  change A.d 0 A.one = 0
  have hu := A.one_mul 0 A.one
  have hl := A.mul_one 1 (A.d 0 A.one)
  have hr := A.one_mul 1 (A.d 0 A.one)
  change A.mul 0 0 A.one A.one = A.one at hu
  have h := A.leibniz 0 0 A.one A.one
  simp only [Int.negOnePow_zero, one_smul] at h
  change A.d 0 (A.mul 0 0 A.one A.one) =
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v))
      (CochainDGAlgebra.leftLeibnizIndex 0 0))
      (A.mul 1 0 (A.d 0 A.one) A.one) +
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v))
      (CochainDGAlgebra.rightLeibnizIndex 0 0))
      (A.mul 0 1 A.one (A.d 0 A.one)) at h
  rw [hu, hl, hr] at h
  exact add_eq_left.mp h.symm

/-- The successor of degree zero in the cochain shape is degree one. -/
theorem up_next_zero : (ComplexShape.up ℤ).next 0 = 1 := by
  simpa using (CochainComplex.next ℤ 0)

/-- The unit of a cochain DGA as a canonical degree-zero cycle. -/
@[stacks 09S8 "unit cycle of a cochain DGA"]
noncomputable def oneCycle (A : CochainDGAlgebra.{u, v} R) : A.cycles 0 :=
  A.toCochainComplex.cyclesMk A.one 1 up_next_zero A.d_one_zero

@[simp] private theorem i_oneCycle (A : CochainDGAlgebra.{u, v} R) :
    A.iCycles 0 A.oneCycle = A.one := by
  exact A.toCochainComplex.i_cyclesMk _ _ _ _

@[simp] private theorem i_cyclesMul (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) :
    A.iCycles (n + m) (A.cyclesMul n m x y) =
      A.mul n m (A.iCycles n x) (A.iCycles m y) := by
  exact A.toCochainComplex.i_cyclesMk _ _ _ _

/-- The unit class in degree-zero cohomology. -/
@[stacks 09S8 "unit in zeroth cochain-DGA cohomology"]
noncomputable def homologyOne (A : CochainDGAlgebra.{u, v} R) : A.homology 0 :=
  A.homologyπ 0 A.oneCycle

/-- The unit class is the class represented by the canonical unit cycle. -/
@[simp]
theorem homologyπ_oneCycle (A : CochainDGAlgebra.{u, v} R) :
    A.homologyπ 0 A.oneCycle = A.homologyOne := rfl

/-- The canonical zeroth cohomology algebra carrier of a cochain DGA. -/
@[stacks 09S8 "zeroth cohomology algebra of a cochain DGA"]
noncomputable abbrev homologyZero (A : CochainDGAlgebra.{u, v} R) : Type v :=
  A.homology 0

/-- Multiplication on zeroth cohomology is the degree-zero cohomology product. -/
@[stacks 09S8 "multiplication on zeroth cochain-DGA cohomology"]
noncomputable instance homologyZeroMul (A : CochainDGAlgebra.{u, v} R) :
    Mul A.homologyZero := ⟨fun x y ↦ A.homologyMul 0 0 x y⟩

/-- The unit on zeroth cohomology is the class of the DGA unit. -/
@[stacks 09S8 "unit on zeroth cochain-DGA cohomology"]
noncomputable instance homologyZeroOne (A : CochainDGAlgebra.{u, v} R) :
    One A.homologyZero := ⟨A.homologyOne⟩

/-- Multiplication on zeroth cohomology is associative. -/
theorem homologyZero_mul_assoc (A : CochainDGAlgebra.{u, v} R)
    (x y z : A.homologyZero) : x * y * z = x * (y * z) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 0)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 0)).mp inferInstance y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 0)).mp inferInstance z
  change A.homologyMul 0 0
      (A.homologyMul 0 0 (A.homologyπ 0 a) (A.homologyπ 0 b))
      (A.homologyπ 0 c) =
    A.homologyMul 0 0 (A.homologyπ 0 a)
      (A.homologyMul 0 0 (A.homologyπ 0 b) (A.homologyπ 0 c))
  erw [A.homologyMul_homologyπ 0 0 a b,
    A.homologyMul_homologyπ 0 0 b c,
    A.homologyMul_homologyπ 0 0 (A.cyclesMul 0 0 a b) c,
    A.homologyMul_homologyπ 0 0 a (A.cyclesMul 0 0 b c)]
  apply congrArg (A.homologyπ 0)
  apply (ModuleCat.mono_iff_injective (A.iCycles 0)).mp inferInstance
  erw [i_cyclesMul A 0 0 (A.cyclesMul 0 0 a b) c,
    i_cyclesMul A 0 0 a (A.cyclesMul 0 0 b c),
    i_cyclesMul A 0 0 a b, i_cyclesMul A 0 0 b c]
  exact A.mul_assoc_apply 0 0 0 (A.iCycles 0 a) (A.iCycles 0 b) (A.iCycles 0 c)

/-- The zeroth cohomology unit acts on the left. -/
theorem homologyZero_one_mul (A : CochainDGAlgebra.{u, v} R)
    (x : A.homologyZero) : 1 * x = x := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 0)).mp inferInstance x
  change A.homologyMul 0 0 (A.homologyπ 0 A.oneCycle) (A.homologyπ 0 a) = _
  erw [A.homologyMul_homologyπ 0 0 A.oneCycle a]
  apply congrArg (A.homologyπ 0)
  apply (ModuleCat.mono_iff_injective (A.iCycles 0)).mp inferInstance
  erw [i_cyclesMul A 0 0 A.oneCycle a, i_oneCycle]
  exact A.one_mul_apply 0 (A.iCycles 0 a)

/-- The zeroth cohomology unit acts on the right. -/
theorem homologyZero_mul_one (A : CochainDGAlgebra.{u, v} R)
    (x : A.homologyZero) : x * 1 = x := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 0)).mp inferInstance x
  change A.homologyMul 0 0 (A.homologyπ 0 a) (A.homologyπ 0 A.oneCycle) = _
  erw [A.homologyMul_homologyπ 0 0 a A.oneCycle]
  apply congrArg (A.homologyπ 0)
  apply (ModuleCat.mono_iff_injective (A.iCycles 0)).mp inferInstance
  erw [i_cyclesMul A 0 0 a A.oneCycle, i_oneCycle]
  exact A.mul_one_apply 0 (A.iCycles 0 a)

private theorem homologyOne_mul (A : CochainDGAlgebra.{u, v} R)
    (x : A.homologyZero) : A.homologyOne * x = x := by
  change (1 : A.homologyZero) * x = x
  exact A.homologyZero_one_mul x

private theorem mul_homologyOne (A : CochainDGAlgebra.{u, v} R)
    (x : A.homologyZero) : x * A.homologyOne = x := by
  change x * (1 : A.homologyZero) = x
  exact A.homologyZero_mul_one x

/-- Zeroth cohomology multiplication distributes over addition on the right. -/
theorem homologyZero_mul_add (A : CochainDGAlgebra.{u, v} R)
    (x y z : A.homologyZero) : x * (y + z) = x * y + x * z := by
  change A.homologyMul 0 0 x (y + z) =
    A.homologyMul 0 0 x y + A.homologyMul 0 0 x z
  exact map_add (A.homologyMul 0 0 x) y z

/-- Zeroth cohomology multiplication distributes over addition on the left. -/
theorem homologyZero_add_mul (A : CochainDGAlgebra.{u, v} R)
    (x y z : A.homologyZero) : (x + y) * z = x * z + y * z := by
  change A.homologyMul 0 0 (x + y) z =
    A.homologyMul 0 0 x z + A.homologyMul 0 0 y z
  rw [map_add, LinearMap.add_apply]

/-- The canonical, generally noncommutative, ring structure on `H⁰(A)`. -/
@[stacks 09S8 "ring structure on zeroth cochain-DGA cohomology"]
noncomputable instance homologyZeroRing (A : CochainDGAlgebra.{u, v} R) :
    Ring A.homologyZero :=
  Ring.ofMinimalAxioms add_assoc zero_add neg_add_cancel
    A.homologyZero_mul_assoc A.homologyZero_one_mul A.homologyZero_mul_one
      A.homologyZero_mul_add A.homologyZero_add_mul

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication is compatible with zeroth cohomology multiplication on the left. -/
theorem smul_homologyZero_mul (A : CochainDGAlgebra.{u, v} R)
    (r : R) (x y : A.homologyZero) : (r • x) * y = r • (x * y) := by
  change A.homologyMulRight 0 0 (r • x) y = r • A.homologyMulRight 0 0 x y
  rw [A.homologyMulRight_smul]
  rfl

/-- Scalar multiplication is compatible with zeroth cohomology multiplication on the right. -/
theorem homologyZero_mul_smul (A : CochainDGAlgebra.{u, v} R)
    (r : R) (x y : A.homologyZero) : x * (r • y) = r • (x * y) := by
  change A.homologyMul 0 0 x (r • y) = r • A.homologyMul 0 0 x y
  exact map_smul (A.homologyMul 0 0 x) r y

/-- The canonical `R`-algebra structure on zeroth cohomology. -/
@[stacks 09S8 "base algebra structure on zeroth cochain-DGA cohomology"]
noncomputable instance homologyZeroAlgebra (A : CochainDGAlgebra.{u, v} R) :
    Algebra R A.homologyZero where
  smul := fun r x ↦ (inferInstance : SMul R (A.homology 0)).smul r x
  algebraMap :=
    { toFun := fun r ↦ r • A.homologyOne
      map_one' := by
        exact one_smul R A.homologyOne
      map_mul' := by
        intro r s
        change (r * s) • A.homologyOne =
          (r • A.homologyOne) * (s • A.homologyOne)
        calc
          (r * s) • A.homologyOne = r • (s • A.homologyOne) :=
            (smul_smul r s A.homologyOne).symm
          _ = r • ((1 : A.homologyZero) * (s • A.homologyOne)) := by
            rw [A.homologyZero_one_mul]
          _ = (r • A.homologyOne) * (s • A.homologyOne) := by
            exact (A.smul_homologyZero_mul r A.homologyOne (s • A.homologyOne)).symm
      map_zero' := by
        exact Module.zero_smul A.homologyOne
      map_add' := by
        intro r s
        exact Module.add_smul r s A.homologyOne }
  commutes' := by
    intro r x
    change (r • A.homologyOne) * x = x * (r • A.homologyOne)
    calc
      (r • A.homologyOne) * x = r • (A.homologyOne * x) :=
        A.smul_homologyZero_mul r A.homologyOne x
      _ = r • x := by rw [homologyOne_mul]
      _ = r • (x * A.homologyOne) := by rw [mul_homologyOne]
      _ = x * (r • A.homologyOne) :=
        (A.homologyZero_mul_smul r x A.homologyOne).symm
  smul_def' := by
    intro r x
    change r • x = (r • A.homologyOne) * x
    calc
      r • x = r • ((1 : A.homologyZero) * x) := by rw [A.homologyZero_one_mul]
      _ = (r • A.homologyOne) * x :=
        (A.smul_homologyZero_mul r A.homologyOne x).symm

/-- The unit of `H⁰(A)` is the cohomology class of the DGA unit. -/
@[simp]
theorem homologyZero_one (A : CochainDGAlgebra.{u, v} R) :
    (1 : A.homologyZero) = A.homologyOne := rfl

/-- Multiplication in `H⁰(A)` is degree-zero cohomology multiplication. -/
@[simp]
theorem homologyZero_mul (A : CochainDGAlgebra.{u, v} R) (x y : A.homologyZero) :
    x * y = A.homologyMul 0 0 x y := rfl

/-- The product of two specified classes in `H⁰(A)` is represented by their cycle product. -/
@[simp, stacks 09S8 "cycle formula for multiplication in zeroth cohomology"]
theorem homologyZero_mul_homologyπ (A : CochainDGAlgebra.{u, v} R)
    (x y : A.cycles 0) :
    A.homologyπ 0 x * A.homologyπ 0 y = A.homologyπ 0 (A.cyclesMul 0 0 x y) := by
  change A.homologyMul 0 0 (A.homologyπ 0 x) (A.homologyπ 0 y) = _
  exact A.homologyMul_homologyπ 0 0 x y

/-- The structural algebra map sends a scalar to its multiple of the cohomology unit. -/
@[simp]
theorem homologyZero_algebraMap (A : CochainDGAlgebra.{u, v} R) (r : R) :
    algebraMap R A.homologyZero r = r • A.homologyOne := by
  change (homologyZeroAlgebra A).algebraMap.toFun r =
    (homologyZeroAlgebra A).smul r A.homologyOne
  rfl

namespace Hom

variable {A B C : CochainDGAlgebra.{u, v} R}

/-- The induced cohomology map preserves the unit class. -/
@[simp]
theorem homologyLinearMap_one (f : Hom A B) :
    f.homologyLinearMap 0 A.homologyOne = B.homologyOne := by
  change f.homologyLinearMap 0 (A.homologyπ 0 A.oneCycle) = B.homologyπ 0 B.oneCycle
  rw [homologyLinearMap_homologyπ]
  apply congrArg (B.homologyπ 0)
  apply (ModuleCat.mono_iff_injective (B.iCycles 0)).mp inferInstance
  have h := congrArg (fun q : A.cycles 0 ⟶ B.X 0 ↦ q A.oneCycle)
    (HomologicalComplex.cyclesMap_i f.toCochainMap 0)
  change B.iCycles 0 (HomologicalComplex.cyclesMap f.toCochainMap 0 A.oneCycle) = _
  change B.iCycles 0 (HomologicalComplex.cyclesMap f.toCochainMap 0 A.oneCycle) =
    f.map 0 (A.iCycles 0 A.oneCycle) at h
  rw [i_oneCycle, f.map_one] at h
  simpa only [i_oneCycle] using h

set_option backward.isDefEq.respectTransparency false in
/-- The algebra homomorphism on zeroth cohomology induced by a cochain-DGA homomorphism. -/
@[stacks 09S8 "map on zeroth cochain-DGA cohomology"]
noncomputable def homologyZeroMap (f : Hom A B) :
    A.homologyZero →ₐ[R] B.homologyZero where
  toFun := f.homologyLinearMap 0
  map_zero' := by
    let f' : A.homologyZero →ₗ[R] B.homologyZero :=
      { toFun := f.homologyLinearMap 0
        map_add' := map_add (f.homologyLinearMap 0)
        map_smul' := map_smul (f.homologyLinearMap 0) }
    have hzero := f'.map_zero
    calc
      f.homologyLinearMap 0 (0 : A.homologyZero) =
          f.homologyLinearMap 0 (0 : A.homology 0) :=
        congrArg (f.homologyLinearMap 0) (by rfl)
      _ = _ := hzero
      _ = (0 : B.homologyZero) := by rfl
  map_one' := f.homologyLinearMap_one
  map_add' := map_add (f.homologyLinearMap 0)
  map_mul' := fun x y ↦ f.homologyLinearMap_mul 0 0 x y
  commutes' := by
    intro r
    rw [homologyZero_algebraMap, homologyZero_algebraMap,
      map_smul, f.homologyLinearMap_one]

/-- The zeroth-cohomology algebra map is the canonical map on homology in degree zero. -/
@[simp]
theorem homologyZeroMap_apply (f : Hom A B) (x : A.homologyZero) :
    f.homologyZeroMap x = f.homologyLinearMap 0 x := rfl

/-- The identity cochain-DGA map induces the identity on zeroth cohomology algebras. -/
@[simp]
theorem homologyZeroMap_id (A : CochainDGAlgebra.{u, v} R) :
    (id A).homologyZeroMap = AlgHom.id R A.homologyZero := by
  apply AlgHom.ext
  intro x
  change (id A).homologyLinearMap 0 x = x
  rw [homologyLinearMap_id]
  rfl

/-- Zeroth-cohomology algebra maps preserve composition. -/
@[simp]
theorem homologyZeroMap_comp (g : Hom B C) (f : Hom A B) :
    (comp g f).homologyZeroMap = g.homologyZeroMap.comp f.homologyZeroMap := by
  apply AlgHom.ext
  intro x
  change (comp g f).homologyLinearMap 0 x =
    g.homologyLinearMap 0 (f.homologyLinearMap 0 x)
  rw [homologyLinearMap_comp]
  rfl

end Hom

/-- Zeroth cohomology as a functor from cochain DGAs to ordinary `R`-algebras. -/
@[stacks 09S8 "zeroth cohomology functor for cochain DGAs"]
noncomputable def homologyZeroFunctor (R : Type u) [CommRing R] :
    CochainDGAlgebra.{u, v} R ⥤ AlgCat.{v} R where
  obj A := AlgCat.of R A.homologyZero
  map f := AlgCat.ofHom (Hom.homologyZeroMap f)
  map_id := by
    intro A
    apply AlgCat.hom_ext
    change (Hom.id A).homologyZeroMap = AlgHom.id R A.homologyZero
    exact Hom.homologyZeroMap_id A
  map_comp := by
    intro A B C f g
    apply AlgCat.hom_ext
    change (Hom.comp g f).homologyZeroMap =
      g.homologyZeroMap.comp f.homologyZeroMap
    exact Hom.homologyZeroMap_comp g f

end CochainDGAlgebra
