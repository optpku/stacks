module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology

/-!
# Multiplication on cohomology of a cochain DGA

This leaf owns the graded multiplication and its functoriality for every cohomological degree.
The degree-zero ring and algebra instances live in `HomologyZero.lean`, which imports this more
general layer.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The successor selected by the cochain shape raises the sum of two degrees by one. -/
theorem up_next_add (n m : ℤ) :
    (ComplexShape.up ℤ).next (n + m) = n + m + 1 := by
  exact CochainComplex.next ℤ (n + m)

/-- The product of two cochain-DGA cycles is again a cycle. -/
theorem d_mul_cycles_eq_zero (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (A.toCochainComplex.d (n + m) (n + m + 1)))
        (A.mul n m (A.iCycles n x) (A.iCycles m y)) = 0 := by
  have hx : A.d n (A.iCycles n x) = 0 := by
    exact congrArg (fun q : A.cycles n ⟶ A.X (n + 1) ↦ q x)
      (A.toCochainComplex.iCycles_d n (n + 1))
  have hy : A.d m (A.iCycles m y) = 0 := by
    exact congrArg (fun q : A.cycles m ⟶ A.X (m + 1) ↦ q y)
      (A.toCochainComplex.iCycles_d m (m + 1))
  change A.d (n + m) (A.mul n m (A.iCycles n x) (A.iCycles m y)) = 0
  have hz (i j : ℤ) (h : i = j) :
      cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) (0 : A.X i) =
        (0 : A.X j) := by
    subst j
    rfl
  rw [A.leibniz_apply, hx, hy]
  simp only [map_zero, LinearMap.zero_apply]
  rw [hz _ _ (leftLeibnizIndex n m), hz _ _ (rightLeibnizIndex n m)]
  simp

/-- Multiplication of cycles, bundled in the canonical cycle object. -/
@[stacks 09S8 "multiplication of cochain-DGA cycles"]
noncomputable def cyclesMul (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) : A.cycles (n + m) :=
  A.toCochainComplex.cyclesMk
    (A.mul n m (A.iCycles n x) (A.iCycles m y)) (n + m + 1)
      (up_next_add n m) (A.d_mul_cycles_eq_zero n m x y)

/-- The underlying value of multiplication on cohomology classes. -/
@[stacks 09S8 "multiplication value on cochain-DGA cohomology"]
noncomputable def homologyMulValue (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.homology n) (y : A.homology m) : A.homology (n + m) :=
  A.homologyπ (n + m)
    (A.cyclesMul n m (A.homologyCycle n x) (A.homologyCycle m y))

set_option backward.isDefEq.respectTransparency false in
/-- Two cycle classes agree exactly when their difference is a boundary. -/
theorem homologyπ_eq_iff_boundary (A : CochainDGAlgebra.{u, v} R) (n : ℤ) (x y : A.cycles n) :
    A.homologyπ n x = A.homologyπ n y ↔
      ∃ a : A.X (n - 1), A.toCochainComplex.d (n - 1) n a =
        A.iCycles n x - A.iCycles n y := by
  let S := A.toCochainComplex.sc n
  have h (z : A.cycles n) :
      S.homologyι (A.homologyπ n z) = S.pOpcycles (A.iCycles n z) :=
    congrArg (fun f : A.cycles n ⟶ S.opcycles ↦ f z) S.homology_π_ι
  have he : A.homologyπ n x = A.homologyπ n y ↔
      S.pOpcycles (A.iCycles n x) = S.pOpcycles (A.iCycles n y) := by
    rw [← h, ← h]
    exact ⟨congrArg S.homologyι,
      fun hxy ↦ (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance hxy⟩
  rw [he, S.moduleCat_pOpcycles_eq_iff]
  exact Iff.of_eq (congrArg (fun p : ℤ ↦ ∃ a : A.X p,
    A.toCochainComplex.d p n a = A.iCycles n x - A.iCycles n y)
    (CochainComplex.prev ℤ n))

private theorem cast_X_zero (A : CochainDGAlgebra.{u, v} R) (i j : ℤ) (h : i = j) :
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) (0 : A.X i) = (0 : A.X j) := by
  subst j
  rfl

private theorem cast_X_smul (A : CochainDGAlgebra.{u, v} R) (i j : ℤ) (h : i = j)
    (r : ℤˣ) (x : A.X i) :
    cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) (r • x) =
      r • cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) x := by
  subst j
  rfl

private theorem cast_X_trans (A : CochainDGAlgebra.{u, v} R) (i j k : ℤ)
    (hij : i = j) (hjk : j = k) (x : A.X i) :
    cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) hjk)
      (cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) hij) x) =
    cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) (hij.trans hjk)) x := by
  subst j
  subst k
  rfl

private theorem cast_mul_left (A : CochainDGAlgebra.{u, v} R) (i j m : ℤ)
    (h : i = j) (x : A.X i) (y : A.X m) :
    cast (congrArg (fun l : ℤ ↦ (A.X l : Type v))
      (congrArg (fun l : ℤ ↦ l + m) h)) (A.mul i m x y) =
    A.mul j m (cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) h) x) y := by
  subst j
  rfl

private theorem cast_mul_right (A : CochainDGAlgebra.{u, v} R) (n i j : ℤ)
    (h : i = j) (x : A.X n) (y : A.X i) :
    cast (congrArg (fun l : ℤ ↦ (A.X l : Type v))
      (congrArg (fun l : ℤ ↦ n + l) h)) (A.mul n i x y) =
    A.mul n j x (cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) h) y) := by
  subst j
  rfl

private theorem cast_d_target (A : CochainDGAlgebra.{u, v} R) (p q : ℤ)
    (h : p + 1 = q) (x : A.X p) :
    cast (congrArg (fun l : ℤ ↦ (A.X l : Type v)) h) (A.d p x) =
      A.toCochainComplex.d p q x := by
  subst q
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homologyπ_eq_of_boundary (A : CochainDGAlgebra.{u, v} R)
    (p q : ℤ) (h : p + 1 = q) (x y : A.cycles q) (a : A.X p)
    (ha : cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) h) (A.d p a) =
      A.iCycles q x - A.iCycles q y) : A.homologyπ q x = A.homologyπ q y := by
  apply (homologyπ_eq_iff_boundary A q x y).mpr
  subst q
  have he := congrArg (fun k : ℤ ↦ ∃ b : A.X k,
    A.toCochainComplex.d k (p + 1) b = A.iCycles (p + 1) x - A.iCycles (p + 1) y)
    (add_sub_cancel_right p 1)
  exact (Iff.of_eq he).mpr ⟨a, ha⟩

private theorem iCycles_cyclesMul (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) :
    A.iCycles (n + m) (A.cyclesMul n m x y) =
      A.mul n m (A.iCycles n x) (A.iCycles m y) :=
  A.toCochainComplex.i_cyclesMk _ _ _ _

private theorem d_iCycles_zero (A : CochainDGAlgebra.{u, v} R) (n : ℤ) (x : A.cycles n) :
    A.d n (A.iCycles n x) = 0 :=
  congrArg (fun f : A.cycles n ⟶ A.X (n + 1) ↦ f x)
    (A.toCochainComplex.iCycles_d n (n + 1))

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the left cycle by a homologous cycle preserves the product class. -/
theorem homologyπ_cyclesMul_congr_left (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x x' : A.cycles n) (y : A.cycles m)
    (hx : A.homologyπ n x = A.homologyπ n x') :
    A.homologyπ (n + m) (A.cyclesMul n m x y) =
      A.homologyπ (n + m) (A.cyclesMul n m x' y) := by
  obtain ⟨a, ha⟩ := (homologyπ_eq_iff_boundary A n x x').mp hx
  have hn : n - 1 + 1 = n := sub_add_cancel n 1
  have hd : n - 1 + m + 1 = n + m := by omega
  apply homologyπ_eq_of_boundary A (n - 1 + m) (n + m) hd _ _
    (A.mul (n - 1) m a (A.iCycles m y))
  have h₀ := A.leibniz_apply (n - 1) m a (A.iCycles m y)
  rw [d_iCycles_zero, map_zero] at h₀
  rw [cast_X_zero A _ _ (rightLeibnizIndex (n - 1) m), smul_zero, add_zero] at h₀
  have h := (congrArg (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) hd)) h₀).trans
    ((cast_X_trans A _ _ _ (leftLeibnizIndex (n - 1) m) hd _).trans
      (cast_mul_left A _ n m hn (A.d (n - 1) a) (A.iCycles m y)))
  have hda := (cast_d_target A (n - 1) n hn a).trans ha
  rw [iCycles_cyclesMul, iCycles_cyclesMul, h, hda, map_sub, LinearMap.sub_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the right cycle by a homologous cycle preserves the product class. -/
theorem homologyπ_cyclesMul_congr_right (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y y' : A.cycles m)
    (hy : A.homologyπ m y = A.homologyπ m y') :
    A.homologyπ (n + m) (A.cyclesMul n m x y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y') := by
  obtain ⟨a, ha⟩ := (homologyπ_eq_iff_boundary A m y y').mp hy
  have hm : m - 1 + 1 = m := sub_add_cancel m 1
  have hd : n + (m - 1) + 1 = n + m := by omega
  -- The additional sign cancels the sign in the right term of the Leibniz rule.
  apply homologyπ_eq_of_boundary A (n + (m - 1)) (n + m) hd _ _
    (n.negOnePow • A.mul n (m - 1) (A.iCycles n x) a)
  have h₀ := A.leibniz_apply n (m - 1) (A.iCycles n x) a
  rw [d_iCycles_zero, map_zero, LinearMap.zero_apply] at h₀
  rw [cast_X_zero A _ _ (leftLeibnizIndex n (m - 1)), zero_add] at h₀
  have hu := (cast_X_trans A _ _ _ (rightLeibnizIndex n (m - 1)) hd
      (A.mul n (m - 1 + 1) (A.iCycles n x) (A.d (m - 1) a))).trans
    (cast_mul_right A n _ m hm (A.iCycles n x) (A.d (m - 1) a))
  have h := (congrArg (cast (congrArg (fun k : ℤ ↦ (A.X k : Type v)) hd)) h₀).trans
    ((cast_X_smul A _ _ hd n.negOnePow _).trans
      (congrArg (fun z : A.X (n + m) ↦ n.negOnePow • z) hu))
  have hda := (cast_d_target A (m - 1) m hm a).trans ha
  rw [iCycles_cyclesMul, iCycles_cyclesMul, map_zsmul_unit, cast_X_smul A _ _ hd, h,
    smul_smul, Int.units_mul_self, one_smul, hda, map_sub]

set_option backward.isDefEq.respectTransparency false in
private theorem homologyCycle_projects (A : CochainDGAlgebra.{u, v} R) (n : ℤ)
    (x : A.homology n) : A.homologyπ n (A.homologyCycle n x) = x := by
  let S := A.toCochainComplex.sc n
  have h := congrArg (fun f : S.moduleCatLeftHomologyData.K ⟶ S.homology ↦
      f (Quotient.out (S.moduleCatHomologyIso.hom x))) S.moduleCatCyclesIso_inv_π
  change A.homologyπ n (A.homologyCycle n x) =
    S.moduleCatHomologyIso.inv
      (Submodule.Quotient.mk (Quotient.out (S.moduleCatHomologyIso.hom x))) at h
  have hq : Submodule.Quotient.mk (Quotient.out (S.moduleCatHomologyIso.hom x)) =
      S.moduleCatHomologyIso.hom x := Quotient.out_eq _
  exact h.trans ((congrArg S.moduleCatHomologyIso.inv hq).trans
    (congrArg (fun f : S.homology ⟶ S.homology ↦ f x) S.moduleCatHomologyIso.hom_inv_id))

/-- The representative-defined value agrees with multiplication of any specified cycles. -/
theorem homologyMulValue_homologyπ (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) :
    A.homologyMulValue n m (A.homologyπ n x) (A.homologyπ m y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y) := by
  unfold homologyMulValue
  calc
    _ = A.homologyπ (n + m)
        (A.cyclesMul n m x (A.homologyCycle m (A.homologyπ m y))) :=
      homologyπ_cyclesMul_congr_left A n m _ x _ (homologyCycle_projects A n _)
    _ = _ := homologyπ_cyclesMul_congr_right A n m x _ y (homologyCycle_projects A m _)

/-- Cohomology multiplication is additive in its right input. -/
theorem homologyMulValue_add_right (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.homology n) (y z : A.homology m) :
    A.homologyMulValue n m x (y + z) =
      A.homologyMulValue n m x y + A.homologyMulValue n m x z := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance z
  rw [← map_add, A.homologyMulValue_homologyπ, A.homologyMulValue_homologyπ,
    A.homologyMulValue_homologyπ, ← map_add]
  apply congrArg (A.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [iCycles_cyclesMul, map_add]

/-- Cohomology multiplication is linear in its right input. -/
theorem homologyMulValue_smul_right (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (r : R) (x : A.homology n) (y : A.homology m) :
    A.homologyMulValue n m x (r • y) = r • A.homologyMulValue n m x y := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  rw [← map_smul, A.homologyMulValue_homologyπ, A.homologyMulValue_homologyπ,
    ← map_smul]
  apply congrArg (A.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [iCycles_cyclesMul, map_smul]

/-- Cohomology multiplication is additive in its left input. -/
theorem homologyMulValue_add_left (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x y : A.homology n) (z : A.homology m) :
    A.homologyMulValue n m (x + y) z =
      A.homologyMulValue n m x z + A.homologyMulValue n m y z := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance y
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance z
  rw [← map_add, A.homologyMulValue_homologyπ, A.homologyMulValue_homologyπ,
    A.homologyMulValue_homologyπ, ← map_add]
  apply congrArg (A.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [iCycles_cyclesMul, map_add, LinearMap.add_apply]

/-- Cohomology multiplication is linear in its left input. -/
theorem homologyMulValue_smul_left (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (r : R) (x : A.homology n) (y : A.homology m) :
    A.homologyMulValue n m (r • x) y = r • A.homologyMulValue n m x y := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  rw [← map_smul, A.homologyMulValue_homologyπ, A.homologyMulValue_homologyπ,
    ← map_smul]
  apply congrArg (A.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (A.iCycles (n + m))).mp inferInstance
  simp only [iCycles_cyclesMul, map_smul, LinearMap.smul_apply]

/-- Multiplication by a fixed cohomology class, linear in the right input. -/
@[stacks 09S8 "right-linear cochain-DGA cohomology multiplication"]
noncomputable def homologyMulRight (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.homology n) : A.homology m →ₗ[R] A.homology (n + m) where
  toFun := A.homologyMulValue n m x
  map_add' := A.homologyMulValue_add_right n m x
  map_smul' := fun r y ↦ A.homologyMulValue_smul_right n m r x y

/-- Right multiplication on cohomology is additive in its left input. -/
theorem homologyMulRight_add (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x y : A.homology n) :
    A.homologyMulRight n m (x + y) =
      A.homologyMulRight n m x + A.homologyMulRight n m y := by
  apply LinearMap.ext
  intro z
  exact A.homologyMulValue_add_left n m x y z

/-- Right multiplication on cohomology is linear in its left input. -/
theorem homologyMulRight_smul (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (r : R) (x : A.homology n) :
    A.homologyMulRight n m (r • x) = r • A.homologyMulRight n m x := by
  apply LinearMap.ext
  intro y
  exact A.homologyMulValue_smul_left n m r x y

/-- The homogeneous bilinear multiplication on cochain-DGA cohomology. -/
@[stacks 09S8 "multiplication on cochain-DGA cohomology"]
noncomputable def homologyMul (A : CochainDGAlgebra.{u, v} R) (n m : ℤ) :
    A.homology n →ₗ[R] A.homology m →ₗ[R] A.homology (n + m) where
  toFun := A.homologyMulRight n m
  map_add' := A.homologyMulRight_add n m
  map_smul' := A.homologyMulRight_smul n m

/-- On specified cycle classes, cohomology multiplication is represented by the DGA product. -/
@[simp, stacks 09S8 "cycle formula for cochain-DGA cohomology multiplication"]
theorem homologyMul_homologyπ (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.cycles n) (y : A.cycles m) :
    A.homologyMul n m (A.homologyπ n x) (A.homologyπ m y) =
      A.homologyπ (n + m) (A.cyclesMul n m x y) := by
  exact A.homologyMulValue_homologyπ n m x y

/-- The chosen cycle representatives in `homologyMulValue` may be replaced by any representatives
of the same cohomology classes. -/
@[stacks 09S8 "independence of cochain-DGA cohomology multiplication representatives"]
theorem homologyMulValue_eq_of_rep (A : CochainDGAlgebra.{u, v} R) (n m : ℤ)
    (x : A.homology n) (y : A.homology m) (x' : A.cycles n) (y' : A.cycles m)
    (hx : A.homologyπ n x' = x) (hy : A.homologyπ m y' = y) :
    A.homologyMulValue n m x y =
      A.homologyπ (n + m) (A.cyclesMul n m x' y') := by
  subst x
  subst y
  exact A.homologyMul_homologyπ n m x' y'

namespace Hom

variable {A B C : CochainDGAlgebra.{u, v} R}

/-- The canonical linear map on cohomology induced by a cochain-DGA homomorphism. -/
noncomputable def homologyLinearMap (f : Hom A B) (n : ℤ) :
    A.homology n →ₗ[R] B.homology n :=
  (HomologicalComplex.homologyMap f.toCochainMap n).hom

/-- The induced map sends a cycle class to the class of the mapped cycle. -/
@[simp]
theorem homologyLinearMap_homologyπ (f : Hom A B) (n : ℤ) (x : A.cycles n) :
    f.homologyLinearMap n (A.homologyπ n x) =
      B.homologyπ n (HomologicalComplex.cyclesMap f.toCochainMap n x) := by
  exact (congrArg (fun q : A.cycles n ⟶ B.homology n ↦ q x)
    (HomologicalComplex.homologyπ_naturality f.toCochainMap n))

/-- The identity cochain-DGA map induces the identity on cohomology. -/
@[simp]
theorem homologyLinearMap_id (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    (id A).homologyLinearMap n = LinearMap.id := by
  unfold homologyLinearMap
  rw [id_toCochainMap, HomologicalComplex.homologyMap_id]
  rfl

/-- Cohomology maps preserve composition of cochain-DGA homomorphisms. -/
@[simp]
theorem homologyLinearMap_comp (g : Hom B C) (f : Hom A B) (n : ℤ) :
    (comp g f).homologyLinearMap n =
      (g.homologyLinearMap n).comp (f.homologyLinearMap n) := by
  unfold homologyLinearMap
  rw [comp_toCochainMap, HomologicalComplex.homologyMap_comp]
  rfl

/-- The induced cohomology map preserves homogeneous multiplication. -/
@[simp]
theorem homologyLinearMap_mul (f : Hom A B) (n m : ℤ)
    (x : A.homology n) (y : A.homology m) :
    f.homologyLinearMap (n + m) (A.homologyMul n m x y) =
      B.homologyMul n m (f.homologyLinearMap n x) (f.homologyLinearMap m y) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).mp inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ m)).mp inferInstance y
  rw [A.homologyMul_homologyπ, homologyLinearMap_homologyπ,
    homologyLinearMap_homologyπ, homologyLinearMap_homologyπ, B.homologyMul_homologyπ]
  apply congrArg (B.homologyπ (n + m))
  apply (ModuleCat.mono_iff_injective (B.iCycles (n + m))).mp inferInstance
  have hi (k : ℤ) (z : A.cycles k) :
      B.iCycles k (HomologicalComplex.cyclesMap f.toCochainMap k z) =
        f.map k (A.iCycles k z) :=
    congrArg (fun q : A.cycles k ⟶ B.X k ↦ q z)
      (HomologicalComplex.cyclesMap_i f.toCochainMap k)
  rw [hi]
  have hm (D : CochainDGAlgebra.{u, v} R) (p q : ℤ)
      (c : D.cycles p) (d : D.cycles q) :
      D.iCycles (p + q) (D.cyclesMul p q c d) =
        D.mul p q (D.iCycles p c) (D.iCycles q d) := by
    exact D.toCochainComplex.i_cyclesMk _ _ _ _
  rw [hm, hm, f.map_mul, hi, hi]

end Hom

end CochainDGAlgebra
