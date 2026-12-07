module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative

/-!
# The graded algebra on homology of a chain DGA

This file equips the canonical Mathlib homology modules of a strictly commutative chain DGA with
their nonnegative graded-algebra structure. Multiplication is defined by choosing cycle
representatives and then multiplying them; the public class formula makes the result independent
of that implementation choice.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The degree-`n` canonical homology module of a chain DGA, restricted to natural degrees. -/
abbrev homologyPiece (A : ChainDGAlgebra.{u, v} R) (n : ℕ) : Type v :=
  A.homology (n : ℤ)

set_option backward.privateInPublic true in
/-- An implementation-only choice of a cycle representing a canonical homology class. -/
private def homologyCycleRepresentative (A : ChainDGAlgebra.{u, v} R) (n : ℕ) :
    A.homologyPiece n → A.cycles (n : ℤ) :=
  Function.surjInv <|
    (ModuleCat.epi_iff_surjective (A.homologyπ (n : ℤ))).mp inferInstance

/-- The selected cycle represents the homology class from which it was chosen. -/
private theorem homologyCycleRepresentative_spec (A : ChainDGAlgebra.{u, v} R) (n : ℕ)
    (x : A.homologyPiece n) :
    A.homologyπ n (A.homologyCycleRepresentative n x) = x := by
  exact Function.surjInv_eq _ x

/-- The successor selected by the chain-complex shape lowers a natural degree by one. -/
theorem down_next_ofNat (n : ℕ) :
    (ComplexShape.down ℤ).next (n : ℤ) = (n : ℤ) - 1 := by
  apply (ComplexShape.down ℤ).next_eq'
  change (n : ℤ) - 1 + 1 = n
  exact sub_add_cancel _ _

private theorem cast_X_zero (A : ChainDGAlgebra.{u, v} R) {i j : ℤ} (h : i = j) :
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) (0 : A.X i) = 0 := by
  subst j
  rfl

private theorem d_cast (A : ChainDGAlgebra.{u, v} R) {i j : ℤ} (h : i = j)
    (x : A.X i) :
    A.d j (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) x) =
      cast (congrArg (fun k : ℤ ↦ (A.X (k - 1) : Type v)) h) (A.d i x) := by
  subst j
  rfl

private theorem d_iCycles (A : ChainDGAlgebra.{u, v} R) (n : ℤ) (x : A.cycles n) :
    A.d n (A.iCycles n x) = 0 := by
  exact congrArg (fun q : A.cycles n ⟶ A.X (n - 1) ↦ q x)
    (A.toChainComplex.iCycles_d n (n - 1))

set_option backward.isDefEq.respectTransparency false in
/-- The product of two cycles in natural degrees is again a cycle. -/
theorem d_nonnegativeMul_cycles_eq_zero (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (A.toChainComplex.d (n + m) ((n + m : ℕ) - 1)))
        (A.nonnegativeMul (A.iCycles n x) (A.iCycles m y)) = 0 := by
  change A.d _ (A.nonnegativeMul (A.iCycles n x) (A.iCycles m y)) = 0
  unfold nonnegativeMul ModuleCat.castLinearMap
  change A.d _ (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) (ofNat_add n m))
    (A.mul n m (A.iCycles n x) (A.iCycles m y))) = 0
  rw [d_cast A (ofNat_add n m)]
  have h : A.d ((n : ℤ) + m) (A.mul n m (A.iCycles n x) (A.iCycles m y)) = 0 := by
    rw [A.leibniz, d_iCycles, d_iCycles]
    simp only [map_zero, LinearMap.zero_apply]
    rw [cast_X_zero A (leftLeibnizIndex (n : ℤ) m),
      cast_X_zero A (rightLeibnizIndex (n : ℤ) m), smul_zero, zero_add]
  rw [h]
  exact cast_X_zero A (congrArg (fun k : ℤ ↦ k - 1) (ofNat_add n m))

/-- Multiplication of cycles, with the result bundled in the canonical cycle object. -/
def cyclesMul (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.cycles ((n + m : ℕ) : ℤ) :=
  A.toChainComplex.cyclesMk
    (A.nonnegativeMul (A.iCycles n x) (A.iCycles m y)) ((n + m : ℕ) - 1)
      (down_next_ofNat (n + m))
      (A.d_nonnegativeMul_cycles_eq_zero n m x y)

@[simp] private theorem i_cyclesMul (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.iCycles (n + m) (A.cyclesMul n m x y) =
      A.nonnegativeMul (A.iCycles n x) (A.iCycles m y) := by
  exact A.toChainComplex.i_cyclesMk _ _ _ _

private theorem homologyClass_heq (A : ChainDGAlgebra.{u, v} R) {n m : ℕ} (h : n = m)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ))
    (hxy : HEq (A.iCycles n x) (A.iCycles m y)) :
    HEq (A.homologyπ n x) (A.homologyπ m y) := by
  subst m
  have hxy' : x = y := (ModuleCat.mono_iff_injective (A.iCycles n)).mp inferInstance
    (eq_of_heq hxy)
  cases hxy'
  rfl

private theorem iCycles_cast (A : ChainDGAlgebra.{u, v} R) {n m : ℕ} (h : n = m)
    (x : A.cycles (n : ℤ)) :
    A.iCycles m (cast (congrArg (fun k : ℕ ↦ (A.cycles (k : ℤ) : Type v)) h) x) =
      cast (congrArg A.nonnegativePiece h) (A.iCycles n x) := by
  subst m
  rfl

private theorem homologyπ_cast (A : ChainDGAlgebra.{u, v} R) {n m : ℕ} (h : n = m)
    (x : A.cycles (n : ℤ)) :
    A.homologyπ m (cast (congrArg (fun k : ℕ ↦ (A.cycles (k : ℤ) : Type v)) h) x) =
      cast (congrArg A.homologyPiece h) (A.homologyπ n x) := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homologyClass_eq_iff_boundary (A : ChainDGAlgebra.{u, v} R) (i : ℤ)
    (x y : A.cycles i) :
    A.homologyπ i x = A.homologyπ i y ↔
      ∃ a : A.X (i + 1), A.toChainComplex.d (i + 1) i a = A.iCycles i x - A.iCycles i y := by
  have h (z : A.cycles i) :
      A.toChainComplex.homologyι i (A.homologyπ i z) =
        (A.toChainComplex.sc i).pOpcycles (A.iCycles i z) :=
    congrArg (fun q : A.cycles i ⟶ A.toChainComplex.opcycles i ↦ q z)
      (A.toChainComplex.homology_π_ι i)
  rw [← ((ModuleCat.mono_iff_injective (A.toChainComplex.homologyι i)).mp
    inferInstance).eq_iff, h, h, ShortComplex.moduleCat_pOpcycles_eq_iff]
  change (∃ a : A.X ((ComplexShape.down ℤ).prev i),
    A.toChainComplex.d _ i a = A.iCycles i x - A.iCycles i y) ↔ _
  rw [ChainComplex.prev ℤ i]

set_option backward.isDefEq.respectTransparency false in
private theorem d_cast_degrees (A : ChainDGAlgebra.{u, v} R) {i j k l : ℤ}
    (h : i = j) (h' : k = l) (x : A.X i) :
    A.toChainComplex.d j l (cast (congrArg (fun t : ℤ ↦ (A.X t : Type v)) h) x) =
      cast (congrArg (fun t : ℤ ↦ (A.X t : Type v)) h') (A.toChainComplex.d i k x) := by
  subst j
  subst l
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mul_boundary_cycle (A : ChainDGAlgebra.{u, v} R) (i j : ℤ)
    (a : A.X (i + 1)) (y : A.cycles j) :
    ∃ b : A.X (i + j + 1), A.toChainComplex.d (i + j + 1) (i + j) b =
      A.mul i j (A.toChainComplex.d (i + 1) i a) (A.iCycles j y) := by
  let h : (i + 1) + j = i + j + 1 := by omega
  refine ⟨cast (congrArg (fun t : ℤ ↦ (A.X t : Type v)) h)
    (A.mul (i + 1) j a (A.iCycles j y)), ?_⟩
  rw [d_cast_degrees A h (show (i + 1) + j - 1 = i + j by omega)]
  rw [A.leibniz, d_iCycles]
  rw [map_zero, cast_X_zero A (rightLeibnizIndex (i + 1) j), smul_zero, add_zero]
  have hm {k l : ℤ} (hkl : k = l) :
      HEq (A.mul k j (A.toChainComplex.d (i + 1) k a) (A.iCycles j y))
        (A.mul l j (A.toChainComplex.d (i + 1) l a) (A.iCycles j y)) := by
    subst l
    rfl
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (hm (by omega))))

set_option backward.isDefEq.respectTransparency false in
private theorem mul_cycle_boundary (A : ChainDGAlgebra.{u, v} R) (i j : ℤ)
    (x : A.cycles i) (b : A.X (j + 1)) :
    ∃ a : A.X (i + j + 1), A.toChainComplex.d (i + j + 1) (i + j) a =
      A.mul i j (A.iCycles i x) (A.toChainComplex.d (j + 1) j b) := by
  let h : i + (j + 1) = i + j + 1 := by omega
  refine ⟨(i.negOnePow : ℤ) • cast (congrArg (fun t : ℤ ↦ (A.X t : Type v)) h)
    (A.mul i (j + 1) (A.iCycles i x) b), ?_⟩
  rw [map_zsmul, d_cast_degrees A h (show i + (j + 1) - 1 = i + j by omega)]
  rw [A.leibniz, d_iCycles]
  rw [map_zero, LinearMap.zero_apply, cast_X_zero A (leftLeibnizIndex i (j + 1)), zero_add]
  have hc {s t : ℤ} (hst : s = t) (z : A.X s) (r : ℤˣ) :
      cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) hst) (r • z) =
        r • cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) hst) z := by
    subst t
    rfl
  rw [hc (show i + (j + 1) - 1 = i + j by omega)]
  change i.negOnePow • (i.negOnePow • (_ : A.X (i + j))) = _
  rw [smul_smul, Int.units_mul_self, one_smul]
  have hm {k l : ℤ} (hkl : k = l) :
      HEq (A.mul i k (A.iCycles i x) (A.toChainComplex.d (j + 1) k b))
        (A.mul i l (A.iCycles i x) (A.toChainComplex.d (j + 1) l b)) := by
    subst l
    rfl
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (hm (by omega))))

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_class_eq_of_boundary (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x x' : A.cycles (n : ℤ)) (y y' : A.cycles (m : ℤ))
    (h : ∃ a : A.X ((n : ℤ) + m + 1),
      A.toChainComplex.d ((n : ℤ) + m + 1) ((n : ℤ) + m) a =
        A.mul n m (A.iCycles n x) (A.iCycles m y) -
          A.mul n m (A.iCycles n x') (A.iCycles m y')) :
    A.homologyπ (n + m) (A.cyclesMul n m x y) =
      A.homologyπ (n + m) (A.cyclesMul n m x' y') := by
  obtain ⟨a, ha⟩ := h
  apply (homologyClass_eq_iff_boundary A ((n + m : ℕ) : ℤ) _ _).mpr
  refine ⟨cast (congrArg (fun t : ℤ ↦ (A.X t : Type v))
    (congrArg (fun t : ℤ ↦ t + 1) (ofNat_add n m))) a, ?_⟩
  erw [d_cast_degrees A (congrArg (fun t : ℤ ↦ t + 1) (ofNat_add n m))
    (ofNat_add n m), ha, i_cyclesMul, i_cyclesMul]
  change ModuleCat.castLinearMap A (ofNat_add n m) (_ - _) = _
  exact map_sub (ModuleCat.castLinearMap A (ofNat_add n m)) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_class_congr_left (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x x' : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ))
    (h : A.homologyπ n x = A.homologyπ n x') :
    A.homologyπ (n + m) (A.cyclesMul n m x y) =
      A.homologyπ (n + m) (A.cyclesMul n m x' y) := by
  obtain ⟨a, ha⟩ := (homologyClass_eq_iff_boundary A n x x').mp h
  obtain ⟨b, hb⟩ := mul_boundary_cycle A n m a y
  apply cyclesMul_class_eq_of_boundary A n m x x' y y
  refine ⟨b, ?_⟩
  rw [hb, ha, map_sub, LinearMap.sub_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_class_congr_right (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y y' : A.cycles (m : ℤ))
    (h : A.homologyπ m y = A.homologyπ m y') :
    A.homologyπ (n + m) (A.cyclesMul n m x y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y') := by
  obtain ⟨b, hb⟩ := (homologyClass_eq_iff_boundary A m y y').mp h
  obtain ⟨a, ha⟩ := mul_cycle_boundary A n m x b
  apply cyclesMul_class_eq_of_boundary A n m x x y y'
  refine ⟨a, ?_⟩
  rw [ha, hb, map_sub]

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The underlying value of multiplication on canonical homology classes. -/
def homologyMulValue (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.homologyPiece n) (y : A.homologyPiece m) : A.homologyPiece (n + m) :=
  A.homologyπ (n + m) <| A.cyclesMul n m
    (homologyCycleRepresentative A n x) (homologyCycleRepresentative A m y)

set_option backward.isDefEq.respectTransparency false in
private theorem homologyMulValue_class (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.homologyMulValue n m (A.homologyπ n x) (A.homologyπ m y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y) := by
  unfold homologyMulValue
  exact (cyclesMul_class_congr_left A n m _ x _
    (homologyCycleRepresentative_spec A n (A.homologyπ n x))).trans
      (cyclesMul_class_congr_right A n m x _ y
        (homologyCycleRepresentative_spec A m (A.homologyπ m y)))

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_add_right (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y z : A.cycles (m : ℤ)) :
    A.cyclesMul n m x (y + z) = A.cyclesMul n m x y + A.cyclesMul n m x z := by
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [i_cyclesMul, map_add, nonnegativeMul_add]

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_smul_right (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (r : R) (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.cyclesMul n m x (r • y) = r • A.cyclesMul n m x y := by
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [i_cyclesMul, map_smul]
  unfold nonnegativeMul
  rw [map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_add_left (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x y : A.cycles (n : ℤ)) (z : A.cycles (m : ℤ)) :
    A.cyclesMul n m (x + y) z = A.cyclesMul n m x z + A.cyclesMul n m y z := by
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [i_cyclesMul, map_add, add_nonnegativeMul]

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesMul_smul_left (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (r : R) (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.cyclesMul n m (r • x) y = r • A.cyclesMul n m x y := by
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [i_cyclesMul, map_smul]
  unfold nonnegativeMul
  rw [map_smul, LinearMap.smul_apply, map_smul]

/-- Homology multiplication is additive in its right input. -/
theorem homologyMulValue_add_right (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.homologyPiece n) (y z : A.homologyPiece m) :
    A.homologyMulValue n m x (y + z) =
      A.homologyMulValue n m x y + A.homologyMulValue n m x z := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance z
  erw [← map_add, homologyMulValue_class, cyclesMul_add_right, map_add,
    homologyMulValue_class, homologyMulValue_class]
  rfl

/-- Homology multiplication is linear in its right input. -/
theorem homologyMulValue_smul_right (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (r : R) (x : A.homologyPiece n) (y : A.homologyPiece m) :
    A.homologyMulValue n m x (r • y) =
      (RingHom.id R) r • A.homologyMulValue n m x y := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  change A.homologyMulValue n m (A.homologyπ n a) (r • A.homologyπ m b) = _
  erw [← map_smul, homologyMulValue_class, cyclesMul_smul_right, map_smul,
    homologyMulValue_class]
  rfl

/-- Multiplication by a fixed homology class as a linear map in the right input. -/
def homologyMulRight (A : ChainDGAlgebra.{u, v} R) (n m : ℕ) (x : A.homologyPiece n) :
    A.homologyPiece m →ₗ[R] A.homologyPiece (n + m) where
  toFun := A.homologyMulValue n m x
  map_add' := A.homologyMulValue_add_right n m x
  map_smul' := fun r y ↦ A.homologyMulValue_smul_right n m r x y

/-- The right-multiplication linear map is additive in its left input. -/
theorem homologyMulRight_add (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x y : A.homologyPiece n) :
    A.homologyMulRight n m (x + y) = A.homologyMulRight n m x + A.homologyMulRight n m y := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance y
  ext z
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance z
  change A.homologyMulValue n m (A.homologyπ n a + A.homologyπ n b) (A.homologyπ m c) =
    A.homologyMulValue n m (A.homologyπ n a) (A.homologyπ m c) +
      A.homologyMulValue n m (A.homologyπ n b) (A.homologyπ m c)
  erw [← map_add, homologyMulValue_class, cyclesMul_add_left, map_add,
    homologyMulValue_class, homologyMulValue_class]
  rfl

/-- The right-multiplication linear map is linear in its left input. -/
theorem homologyMulRight_smul (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (r : R) (x : A.homologyPiece n) :
    A.homologyMulRight n m (r • x) = r • A.homologyMulRight n m x := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  ext y
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  change A.homologyMulValue n m (r • A.homologyπ n a) (A.homologyπ m b) =
    r • A.homologyMulValue n m (A.homologyπ n a) (A.homologyπ m b)
  erw [← map_smul, homologyMulValue_class, cyclesMul_smul_left, map_smul,
    homologyMulValue_class]
  rfl

/-- The homogeneous bilinear multiplication on canonical homology modules. -/
def homologyMul (A : ChainDGAlgebra.{u, v} R) (n m : ℕ) :
    A.homologyPiece n →ₗ[R] A.homologyPiece m →ₗ[R] A.homologyPiece (n + m) where
  toFun := A.homologyMulRight n m
  map_add' := A.homologyMulRight_add n m
  map_smul' := A.homologyMulRight_smul n m

/-- On classes represented by specified cycles, homology multiplication is represented by the
chain-level product. -/
theorem homologyMul_class (A : ChainDGAlgebra.{u, v} R) (n m : ℕ)
    (x : A.cycles (n : ℤ)) (y : A.cycles (m : ℤ)) :
    A.homologyMul n m (A.homologyπ n x) (A.homologyπ m y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y) := by
  exact homologyMulValue_class A n m x y

set_option backward.isDefEq.respectTransparency false in
/-- The chain-level unit is a degree-zero cycle. -/
theorem d_one_eq_zero (A : ChainDGAlgebra.{u, v} R) :
    ((forget₂ (ModuleCat.{v} R) Ab).map (A.toChainComplex.d 0 (-1))) A.one = 0 := by
  change A.d 0 A.one = 0
  have hu := A.one_mul 0 A.one
  have hl := A.mul_one (-1) (A.d 0 A.one)
  have hr := A.one_mul (-1) (A.d 0 A.one)
  change A.mul 0 0 A.one A.one = A.one at hu
  have h := A.leibniz 0 0 A.one A.one
  simp only [Int.negOnePow_zero, one_smul] at h
  change A.d 0 (A.mul 0 0 A.one A.one) =
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) (add_zero (-1)))
      (A.mul (-1) 0 (A.d 0 A.one) A.one) +
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) (zero_add (-1)))
      (A.mul 0 (-1) A.one (A.d 0 A.one)) at h
  rw [hu, hl, hr] at h
  exact add_eq_left.mp h.symm

/-- The chain-complex successor of degree zero is degree minus one. -/
theorem down_next_zero : (ComplexShape.down ℤ).next 0 = -1 := by
  exact down_next_ofNat 0

/-- The unit cycle of a chain DGA. -/
def oneCycle (A : ChainDGAlgebra.{u, v} R) : A.cycles 0 :=
  A.toChainComplex.cyclesMk A.one (-1) down_next_zero A.d_one_eq_zero

@[simp] private theorem i_oneCycle (A : ChainDGAlgebra.{u, v} R) :
    A.iCycles 0 A.oneCycle = A.one := by
  exact A.toChainComplex.i_cyclesMk _ _ _ _

/-- The unit class in degree-zero homology. -/
def homologyOne (A : ChainDGAlgebra.{u, v} R) : A.homologyPiece 0 :=
  A.homologyπ 0 A.oneCycle

/-- The canonical multiplication operation on nonnegative homology pieces. -/
noncomputable instance homologyGMul (A : ChainDGAlgebra.{u, v} R) :
    GradedMonoid.GMul A.homologyPiece where
  mul := fun x y ↦ A.homologyMul _ _ x y

/-- The canonical unit on nonnegative homology pieces. -/
noncomputable instance homologyGOne (A : ChainDGAlgebra.{u, v} R) :
    GradedMonoid.GOne A.homologyPiece where
  one := A.homologyOne

set_option backward.isDefEq.respectTransparency false in
/-- The homology unit acts on the left. -/
theorem homology_one_mul (A : ChainDGAlgebra.{u, v} R) (x : GradedMonoid A.homologyPiece) :
    1 * x = x := by
  rcases x with ⟨n, x⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  change GradedMonoid.mk (0 + n)
    (A.homologyMul 0 n (A.homologyπ 0 A.oneCycle) (A.homologyπ n a)) = _
  erw [A.homologyMul_class 0 n A.oneCycle a]
  apply Sigma.ext (Nat.zero_add n)
  apply homologyClass_heq A (Nat.zero_add n)
  erw [i_cyclesMul A 0 n A.oneCycle a, i_oneCycle]
  exact (Sigma.mk.inj (A.nonnegative_one_mul ⟨n, A.iCycles n a⟩)).2

set_option backward.isDefEq.respectTransparency false in
/-- The homology unit acts on the right. -/
theorem homology_mul_one (A : ChainDGAlgebra.{u, v} R) (x : GradedMonoid A.homologyPiece) :
    x * 1 = x := by
  rcases x with ⟨n, x⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  change GradedMonoid.mk (n + 0)
    (A.homologyMul n 0 (A.homologyπ n a) (A.homologyπ 0 A.oneCycle)) = _
  erw [A.homologyMul_class n 0 a A.oneCycle]
  apply Sigma.ext (Nat.add_zero n)
  apply homologyClass_heq A (Nat.add_zero n)
  erw [i_cyclesMul A n 0 a A.oneCycle, i_oneCycle]
  exact (Sigma.mk.inj (A.nonnegative_mul_one ⟨n, A.iCycles n a⟩)).2

set_option backward.isDefEq.respectTransparency false in
/-- Homology multiplication is associative. -/
theorem homology_mul_assoc (A : ChainDGAlgebra.{u, v} R) (x y z : GradedMonoid A.homologyPiece) :
    x * y * z = x * (y * z) := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  rcases z with ⟨k, z⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ i)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ j)).mp inferInstance y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ k)).mp inferInstance z
  change GradedMonoid.mk ((i + j) + k)
    (A.homologyMul (i + j) k
      (A.homologyMul i j (A.homologyπ i a) (A.homologyπ j b)) (A.homologyπ k c)) =
    GradedMonoid.mk (i + (j + k))
      (A.homologyMul i (j + k) (A.homologyπ i a)
        (A.homologyMul j k (A.homologyπ j b) (A.homologyπ k c)))
  erw [A.homologyMul_class i j a b, A.homologyMul_class j k b c,
    A.homologyMul_class (i + j) k (A.cyclesMul i j a b) c,
    A.homologyMul_class i (j + k) a (A.cyclesMul j k b c)]
  apply Sigma.ext (Nat.add_assoc i j k)
  apply homologyClass_heq A (Nat.add_assoc i j k)
  have h := (Sigma.mk.inj (A.nonnegative_mul_assoc
    ⟨i, A.iCycles i a⟩ ⟨j, A.iCycles j b⟩ ⟨k, A.iCycles k c⟩)).2
  change HEq (A.nonnegativeMul (A.nonnegativeMul (A.iCycles i a) (A.iCycles j b)) (A.iCycles k c))
    (A.nonnegativeMul (A.iCycles i a) (A.nonnegativeMul (A.iCycles j b) (A.iCycles k c))) at h
  erw [i_cyclesMul A (i + j) k (A.cyclesMul i j a b) c,
    i_cyclesMul A i (j + k) a (A.cyclesMul j k b c),
    i_cyclesMul A i j a b, i_cyclesMul A j k b c]
  exact h

/-- Homology multiplication sends a zero right factor to zero. -/
theorem homologyMul_zero (A : ChainDGAlgebra.{u, v} R) {n m : ℕ}
    (x : A.homologyPiece n) :
    GradedMonoid.GMul.mul x (0 : A.homologyPiece m) = 0 := by
  exact map_zero (A.homologyMul n m x)

/-- Homology multiplication sends a zero left factor to zero. -/
theorem zero_homologyMul (A : ChainDGAlgebra.{u, v} R) {n m : ℕ}
    (y : A.homologyPiece m) :
    GradedMonoid.GMul.mul (0 : A.homologyPiece n) y = 0 := by
  change A.homologyMul n m 0 y = 0
  rw [map_zero, LinearMap.zero_apply]

/-- Homology multiplication distributes over addition on the right. -/
theorem homologyMul_add (A : ChainDGAlgebra.{u, v} R) {n m : ℕ}
    (x : A.homologyPiece n) (y z : A.homologyPiece m) :
    GradedMonoid.GMul.mul x (y + z) =
      GradedMonoid.GMul.mul x y + GradedMonoid.GMul.mul x z := by
  exact map_add (A.homologyMul n m x) y z

/-- Homology multiplication distributes over addition on the left. -/
theorem add_homologyMul (A : ChainDGAlgebra.{u, v} R) {n m : ℕ}
    (x y : A.homologyPiece n) (z : A.homologyPiece m) :
    GradedMonoid.GMul.mul (x + y) z =
      GradedMonoid.GMul.mul x z + GradedMonoid.GMul.mul y z := by
  change A.homologyMul n m (x + y) z = _
  rw [map_add, LinearMap.add_apply]
  rfl

/-- The nonnegative homology pieces inherit the distributive homogeneous multiplication laws. -/
noncomputable instance homologyGNonUnitalNonAssocSemiring (A : ChainDGAlgebra.{u, v} R) :
    DirectSum.GNonUnitalNonAssocSemiring A.homologyPiece where
  mul_zero := A.homologyMul_zero
  zero_mul := A.zero_homologyMul
  mul_add := A.homologyMul_add
  add_mul := A.add_homologyMul

/-- The nonnegative homology pieces inherit the homogeneous monoid laws. -/
noncomputable instance homologyGMonoid (A : ChainDGAlgebra.{u, v} R) :
    GradedMonoid.GMonoid A.homologyPiece where
  one_mul := A.homology_one_mul
  mul_one := A.homology_mul_one
  mul_assoc := A.homology_mul_assoc

/-- The natural-number cast in degree-zero homology. -/
def homologyNatCast (A : ChainDGAlgebra.{u, v} R) (n : ℕ) : A.homologyPiece 0 :=
  n • A.homologyOne

/-- The degree-zero homology cast sends zero to zero. -/
theorem homologyNatCast_zero (A : ChainDGAlgebra.{u, v} R) : A.homologyNatCast 0 = 0 := by
  exact zero_nsmul A.homologyOne

/-- The degree-zero homology cast preserves successors. -/
theorem homologyNatCast_succ (A : ChainDGAlgebra.{u, v} R) (n : ℕ) :
    A.homologyNatCast (n + 1) = A.homologyNatCast n + A.homologyOne := by
  exact succ_nsmul A.homologyOne n

/-- The nonnegative homology pieces form a graded semiring. -/
noncomputable instance homologyGSemiring (A : ChainDGAlgebra.{u, v} R) :
    DirectSum.GSemiring A.homologyPiece where
  natCast := A.homologyNatCast
  natCast_zero := A.homologyNatCast_zero
  natCast_succ := A.homologyNatCast_succ

/-- The structural scalar map into degree-zero homology. -/
def homologyAlgebraMap (A : ChainDGAlgebra.{u, v} R) : R →+ A.homologyPiece 0 :=
  (LinearMap.toSpanSingleton R (A.homologyPiece 0) A.homologyOne).toAddMonoidHom

/-- The homology scalar map preserves one. -/
theorem homologyAlgebraMap_one (A : ChainDGAlgebra.{u, v} R) :
    A.homologyAlgebraMap 1 = GradedMonoid.GOne.one := by
  exact one_smul R A.homologyOne

/-- The homology scalar map preserves multiplication. -/
theorem homologyAlgebraMap_mul (A : ChainDGAlgebra.{u, v} R) (r s : R) :
    GradedMonoid.mk 0 (A.homologyAlgebraMap (r * s)) =
      GradedMonoid.mk 0
        (GradedMonoid.GMul.mul (A.homologyAlgebraMap r) (A.homologyAlgebraMap s)) := by
  apply congrArg (GradedMonoid.mk 0)
  change (r * s) • A.homologyOne = A.homologyMul 0 0 (r • A.homologyOne) (s • A.homologyOne)
  rw [show A.homologyMul 0 0 (r • A.homologyOne) = r • A.homologyMul 0 0 A.homologyOne from
    map_smul (A.homologyMul 0 0) r A.homologyOne]
  rw [LinearMap.smul_apply, map_smul]
  have h : A.homologyMul 0 0 A.homologyOne A.homologyOne = A.homologyOne := by
    exact eq_of_heq (Sigma.mk.inj (A.homology_one_mul ⟨0, A.homologyOne⟩)).2
  rw [h, mul_smul]

/-- Scalars commute with every homogeneous homology class. -/
theorem homologyAlgebraMap_commutes (A : ChainDGAlgebra.{u, v} R) (r : R)
    (x : GradedMonoid A.homologyPiece) :
    GradedMonoid.mk 0 (A.homologyAlgebraMap r) * x =
      x * GradedMonoid.mk 0 (A.homologyAlgebraMap r) := by
  rcases x with ⟨n, x⟩
  calc
    GradedMonoid.mk 0 (A.homologyAlgebraMap r) * GradedMonoid.mk n x =
        r • (1 * GradedMonoid.mk n x) := by
      change GradedMonoid.mk (0 + n) (A.homologyMul 0 n (r • A.homologyOne) x) =
        GradedMonoid.mk (0 + n) (r • A.homologyMul 0 n A.homologyOne x)
      rw [map_smul, LinearMap.smul_apply]
    _ = r • GradedMonoid.mk n x :=
      congrArg (fun y : GradedMonoid A.homologyPiece ↦ r • y) (A.homology_one_mul _)
    _ = r • (GradedMonoid.mk n x * 1) :=
      congrArg (fun y : GradedMonoid A.homologyPiece ↦ r • y) (A.homology_mul_one _).symm
    _ = GradedMonoid.mk n x * GradedMonoid.mk 0 (A.homologyAlgebraMap r) := by
      change GradedMonoid.mk (n + 0) (r • A.homologyMul n 0 x A.homologyOne) =
        GradedMonoid.mk (n + 0) (A.homologyMul n 0 x (r • A.homologyOne))
      rw [map_smul]

/-- Scalar multiplication agrees with multiplication by the degree-zero scalar class. -/
theorem homologyAlgebraMap_smul (A : ChainDGAlgebra.{u, v} R) (r : R)
    (x : GradedMonoid A.homologyPiece) :
    r • x = GradedMonoid.mk 0 (A.homologyAlgebraMap r) * x := by
  rcases x with ⟨n, x⟩
  calc
    r • GradedMonoid.mk n x = r • (1 * GradedMonoid.mk n x) :=
      congrArg (fun y : GradedMonoid A.homologyPiece ↦ r • y) (A.homology_one_mul _).symm
    _ = GradedMonoid.mk 0 (A.homologyAlgebraMap r) * GradedMonoid.mk n x := by
      change GradedMonoid.mk (0 + n) (r • A.homologyMul 0 n A.homologyOne x) =
        GradedMonoid.mk (0 + n) (A.homologyMul 0 n (r • A.homologyOne) x)
      rw [map_smul, LinearMap.smul_apply]

/-- The nonnegative homology pieces inherit their graded `R`-algebra structure. -/
noncomputable instance homologyGAlgebra (A : ChainDGAlgebra.{u, v} R) :
    DirectSum.GAlgebra R A.homologyPiece where
  toFun := A.homologyAlgebraMap
  map_one := A.homologyAlgebraMap_one
  map_mul := A.homologyAlgebraMap_mul
  commutes := A.homologyAlgebraMap_commutes
  smul_def := A.homologyAlgebraMap_smul

set_option backward.isDefEq.respectTransparency false in
/-- Graded commutativity descends to homology. -/
theorem homology_mul_comm (A : ChainDGAlgebra.{u, v} R) [A.IsCommutative]
    (n m : ℕ) (x : A.homologyPiece n) (y : A.homologyPiece m) :
    GradedMonoid.GMul.mul x y =
      cast (congrArg A.homologyPiece (Nat.add_comm m n))
        (((-1 : R) ^ (n * m)) • GradedMonoid.GMul.mul y x) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  change A.homologyMul n m (A.homologyπ n a) (A.homologyπ m b) =
    cast (congrArg A.homologyPiece (Nat.add_comm m n))
      (((-1 : R) ^ (n * m)) • A.homologyMul m n (A.homologyπ m b) (A.homologyπ n a))
  erw [A.homologyMul_class, A.homologyMul_class, ← map_smul, ← homologyπ_cast A (Nat.add_comm m n)]
  apply congrArg (A.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  erw [i_cyclesMul, iCycles_cast A (Nat.add_comm m n), map_smul, i_cyclesMul]
  exact A.nonnegative_mul_comm n m (A.iCycles n a) (A.iCycles m b)

set_option backward.isDefEq.respectTransparency false in
/-- Odd-degree homology classes have square zero in a strictly commutative chain DGA. -/
theorem homology_sq_eq_zero_of_odd (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    {n : ℕ} (hn : Odd n) (x : A.homologyPiece n) :
    GradedMonoid.GMul.mul x x = 0 := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  change A.homologyMul n n (A.homologyπ n a) (A.homologyπ n a) = 0
  rw [A.homologyMul_class]
  have h : A.cyclesMul n n a a = 0 := by
    apply (ModuleCat.mono_iff_injective (A.iCycles (n + n))).mp inferInstance
    rw [i_cyclesMul, map_zero]
    exact A.nonnegative_sq_eq_zero_of_odd hn (A.iCycles n a)
  rw [h, map_zero]

/-- Strict graded commutativity descends canonically to nonnegative homology. -/
noncomputable instance homologyIsStrictlyCommutative
    (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative] :
    DirectSum.Graded.IsStrictlyCommutative R A.homologyPiece where
  mul_comm := A.homology_mul_comm
  sq_eq_zero_of_odd := A.homology_sq_eq_zero_of_odd

/-- The canonical nonnegatively graded algebra carried by the Mathlib homology modules of a
strictly commutative chain DGA. -/
noncomputable def homologyNonnegativePart
    (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative] :
    NonnegGradedAlgebra.{u, v} R where
  piece := A.homologyPiece
  pieceAddCommGroup := fun _ ↦ inferInstance
  pieceModule := fun _ ↦ inferInstance
  pieceGSemiring := A.homologyGSemiring
  pieceGAlgebra := A.homologyGAlgebra
  pieceIsStrictlyCommutative := A.homologyIsStrictlyCommutative

namespace Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

/-- The linear map on degree-`n` homology induced by a chain-DGA homomorphism. -/
noncomputable def homologyLinearMap (f : Hom A B) (n : ℤ) :
    A.homology n →ₗ[R] B.homology n :=
  (HomologicalComplex.homologyMap f.toChainMap n).hom

/-- Evaluation of the induced homology linear map is evaluation of Mathlib's canonical homology
map for the underlying chain map. -/
@[simp] theorem homologyLinearMap_apply (f : Hom A B) (n : ℤ) (x : A.homology n) :
    f.homologyLinearMap n x =
      (HomologicalComplex.homologyMap f.toChainMap n).hom x := by
  rfl

/-- The induced homology map sends a cycle class to the class of the mapped cycle. -/
@[simp] theorem homologyLinearMap_homologyπ (f : Hom A B) (n : ℤ) (x : A.cycles n) :
    f.homologyLinearMap n (A.homologyπ n x) =
      B.homologyπ n (HomologicalComplex.cyclesMap f.toChainMap n x) := by
  exact congrArg (fun q : A.cycles n ⟶ B.homology n ↦ q x)
    (HomologicalComplex.homologyπ_naturality f.toChainMap n)

/-- The identity chain-DGA homomorphism induces the identity on homology. -/
@[simp] theorem homologyLinearMap_id (A : ChainDGAlgebra.{u, v} R) (n : ℤ) :
    (id A).homologyLinearMap n = LinearMap.id := by
  exact congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_id A.toChainComplex n)

/-- The homology linear map of a composite is the composite of the homology linear maps. -/
@[simp] theorem homologyLinearMap_comp (g : Hom B C) (f : Hom A B) (n : ℤ) :
    (comp g f).homologyLinearMap n =
      (g.homologyLinearMap n).comp (f.homologyLinearMap n) := by
  exact congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyMap_comp f.toChainMap g.toChainMap n)

set_option backward.isDefEq.respectTransparency false in
/-- The induced homology map preserves the degree-zero unit class. -/
@[simp] theorem homologyLinearMap_one (f : Hom A B) :
    f.homologyLinearMap 0 A.homologyOne = B.homologyOne := by
  change f.homologyLinearMap 0 (A.homologyπ 0 A.oneCycle) = B.homologyπ 0 B.oneCycle
  rw [homologyLinearMap_homologyπ]
  apply congrArg (B.homologyπ 0)
  apply (ModuleCat.mono_iff_injective (B.iCycles 0)).mp inferInstance
  have h := congrArg (fun q : A.cycles 0 ⟶ B.X 0 ↦ q A.oneCycle)
    (HomologicalComplex.cyclesMap_i f.toChainMap 0)
  change B.iCycles 0 (HomologicalComplex.cyclesMap f.toChainMap 0 A.oneCycle) = _
  change B.iCycles 0 (HomologicalComplex.cyclesMap f.toChainMap 0 A.oneCycle) =
    f.toChainMap.f 0 (A.iCycles 0 A.oneCycle) at h
  rw [i_oneCycle, f.map_one] at h
  simpa only [i_oneCycle] using h

private theorem chainMap_cast (f : Hom A B) {i j : ℤ} (h : i = j) (x : A.X i) :
    f.toChainMap.f j (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) x) =
      cast (congrArg (fun k : ℤ ↦ (B.X k : Type v)) h) (f.toChainMap.f i x) := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The induced homology map preserves homogeneous multiplication. -/
@[simp] theorem homologyLinearMap_mul (f : Hom A B) (n m : ℕ)
    (x : A.homologyPiece n) (y : A.homologyPiece m) :
    f.homologyLinearMap (n + m) (A.homologyMul n m x y) =
      B.homologyMul n m (f.homologyLinearMap n x) (f.homologyLinearMap m y) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  rw [A.homologyMul_class, homologyLinearMap_homologyπ,
    homologyLinearMap_homologyπ, homologyLinearMap_homologyπ, B.homologyMul_class]
  apply congrArg (B.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (B.iCycles (n + m))).mp inferInstance
  have h (i : ℤ) (c : A.cycles i) :
      B.iCycles i (HomologicalComplex.cyclesMap f.toChainMap i c) =
        f.toChainMap.f i (A.iCycles i c) :=
    congrArg (fun q : A.cycles i ⟶ B.X i ↦ q c)
      (HomologicalComplex.cyclesMap_i f.toChainMap i)
  rw [h, i_cyclesMul, i_cyclesMul, h, h]
  unfold nonnegativeMul ModuleCat.castLinearMap
  change f.toChainMap.f (n + m : ℕ)
      (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) (ofNat_add n m))
        (A.mul n m (A.iCycles n a) (A.iCycles m b))) =
    cast (congrArg (fun k : ℤ ↦ (B.X k : Type v)) (ofNat_add n m))
      (B.mul n m (f.toChainMap.f n (A.iCycles n a)) (f.toChainMap.f m (A.iCycles m b)))
  rw [chainMap_cast f (ofNat_add n m), f.map_mul]

/-- A chain-DGA homomorphism induces a degree-preserving homomorphism between the canonical
nonnegative graded algebras on homology. -/
noncomputable def homologyHom (f : Hom A B)
    [A.IsStrictlyCommutative] [B.IsStrictlyCommutative] :
    NonnegGradedAlgebra.Hom A.homologyNonnegativePart B.homologyNonnegativePart where
  map n := f.homologyLinearMap n
  map_one := f.homologyLinearMap_one
  map_mul := f.homologyLinearMap_mul

/-- The degree-`n` linear map stored by `homologyHom` is the canonical homology linear map. -/
@[simp] theorem homologyHom_map (f : Hom A B)
    [A.IsStrictlyCommutative] [B.IsStrictlyCommutative] (n : ℕ) :
    f.homologyHom.map n = f.homologyLinearMap n := by
  rfl

/-- The homogeneous component of `homologyHom` is the canonical homology linear map. -/
@[simp] theorem homologyHom_apply (f : Hom A B)
    [A.IsStrictlyCommutative] [B.IsStrictlyCommutative]
    (n : ℕ) (x : A.homologyPiece n) :
    f.homologyHom n x = f.homologyLinearMap n x := by
  rfl

/-- The graded homology homomorphism induced by the identity is the identity. -/
@[simp] theorem homologyHom_id (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative] :
    (id A).homologyHom = 𝟙 A.homologyNonnegativePart := by
  have ext_map {X Y : NonnegGradedAlgebra.{u, v} R}
      {f g : NonnegGradedAlgebra.Hom X Y} (h : ∀ n, f.map n = g.map n) : f = g := by
    cases f with
    | mk f hf₁ hf₂ =>
      cases g with
      | mk g hg₁ hg₂ =>
        have hfg : f = g := funext h
        cases hfg
        rfl
  apply ext_map
  intro n
  exact homologyLinearMap_id A n

/-- The graded homology homomorphism preserves composition. -/
@[simp] theorem homologyHom_comp (g : Hom B C) (f : Hom A B)
    [A.IsStrictlyCommutative] [B.IsStrictlyCommutative] [C.IsStrictlyCommutative] :
    (comp g f).homologyHom =
      NonnegGradedAlgebra.Hom.comp g.homologyHom f.homologyHom := by
  have ext_map {X Y : NonnegGradedAlgebra.{u, v} R}
      {f g : NonnegGradedAlgebra.Hom X Y} (h : ∀ n, f.map n = g.map n) : f = g := by
    cases f with
    | mk f hf₁ hf₂ =>
      cases g with
      | mk g hg₁ hg₂ =>
        have hfg : f = g := funext h
        cases hfg
        rfl
  apply ext_map
  intro n
  exact homologyLinearMap_comp g f n

end Hom

end ChainDGAlgebra
