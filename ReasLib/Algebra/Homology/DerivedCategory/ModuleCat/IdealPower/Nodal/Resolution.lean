module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Prod
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Ext
public import ReasLib.CategoryTheory.Abelian.Projective.Ext.Linear

/-!
# The nodal ring and its periodic projective resolution

The ring `k[[x, y]] / (x * y)`, its coordinate ideals, and the explicit
two-periodic projective resolution of `A / (y)`.

@stack 0EH2
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open IadicFiniteModuleSystem.Ext
open MvPowerSeries

noncomputable section

universe u

namespace IadicFiniteModuleSystem.Ext.Nodal

/-- The two-variable formal power series ring `k[[x, y]]`. -/
@[stacks 0EH2 "two-variable formal power series ring in the nodal example"]
abbrev PowerSeriesRing (k : Type u) [Field k] : Type u :=
  MvPowerSeries (Fin 2) k

/-- The nodal relation `x * y` inside `k[[x, y]]`. -/
@[stacks 0EH2 "nodal relation"]
abbrev relation (k : Type u) [Field k] : PowerSeriesRing k :=
  X (0 : Fin 2) * X (1 : Fin 2)

/-- The nodal complete local ring `k[[x, y]] / (x * y)`. -/
@[stacks 0EH2 "nodal complete local ring"]
abbrev Ring (k : Type u) [Field k] : Type u :=
  PowerSeriesRing k ⧸ Ideal.span ({relation k} : Set (PowerSeriesRing k))

/-- The image of `x` in the nodal ring. -/
@[stacks 0EH2 "first nodal coordinate"]
abbrev x (k : Type u) [Field k] : Ring k :=
  Ideal.Quotient.mk _ (X (0 : Fin 2))

/-- The image of `y` in the nodal ring. -/
@[stacks 0EH2 "second nodal coordinate"]
abbrev y (k : Type u) [Field k] : Ring k :=
  Ideal.Quotient.mk _ (X (1 : Fin 2))

/-- The ideal `(x)` in the nodal ring. -/
@[stacks 0EH2 "distinguished ideal in the nodal counterexample"]
abbrev idealX (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.span ({x k} : Set (Ring k))

/-- The ideal `(y)` in the nodal ring. -/
@[stacks 0EH2 "second coordinate ideal in the nodal example"]
abbrev idealY (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.span ({y k} : Set (Ring k))

/-- The source module `M = A / (y)`; the final counterexample specializes the target to `N = M`. -/
@[stacks 0EH2 "module in the nodal Ext counterexample"]
abbrev quotientModule (k : Type u) [Field k] : ModuleCat (Ring k) :=
  ModuleCat.of (Ring k) ((Ring k) ⧸ idealY k)

/-- The nodal coordinates satisfy the defining relation `x * y = 0`. -/
@[simp, stacks 0EH2 "defining relation in the nodal ring"]
theorem x_mul_y (k : Type u) [Field k] : x k * y k = 0 := by
  rw [x, y, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (relation k))

/-- The nodal coordinates also satisfy the reversed defining relation `y * x = 0`. -/
@[simp, stacks 0EH2 "reversed defining relation in the nodal ring"]
theorem y_mul_x (k : Type u) [Field k] : y k * x k = 0 := by
  simpa only [mul_comm] using x_mul_y k

private theorem powerSeriesX_ne_zero (k : Type u) [Field k] (i : Fin 2) :
    (X i : PowerSeriesRing k) ≠ 0 := by
  intro h
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simpa using hcoeff

private theorem quotient_mul_factor (k : Type u) [Field k]
    (a b : PowerSeriesRing k) (ha : a ≠ 0) (hab : relation k = a * b)
    (z : Ring k) (hz : Ideal.Quotient.mk _ a * z = 0) :
    ∃ w : Ring k, Ideal.Quotient.mk _ b * w = z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : a * f ∈ Ideal.span ({relation k} : Set (PowerSeriesRing k)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using hz)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hf : f = b * g := mul_left_cancel₀ ha (by simpa only [hab, mul_assoc] using hg)
  refine ⟨Ideal.Quotient.mk _ g, ?_⟩
  rw [← map_mul, ← hf]

private theorem ambientMulXKernel (k : Type u) [Field k]
    (z : Ring k) (hz : x k * z = 0) : ∃ w : Ring k, y k * w = z :=
  quotient_mul_factor k _ _ (powerSeriesX_ne_zero k 0) rfl z hz

private theorem ambientMulYKernel (k : Type u) [Field k]
    (z : Ring k) (hz : y k * z = 0) : ∃ w : Ring k, x k * w = z :=
  quotient_mul_factor k _ _ (powerSeriesX_ne_zero k 1) (mul_comm _ _) z hz

/-- The regular module used in every term of the ambient periodic resolution. -/
@[stacks 0EH2 "regular module in the ambient periodic resolution"]
abbrev regularModule (k : Type u) [Field k] : ModuleCat (Ring k) :=
  ModuleCat.of (Ring k) (Ring k)

/-- Multiplication by `x` on the regular nodal-ring module. -/
@[stacks 0EH2 "multiplication by x in the ambient periodic resolution"]
abbrev mulX (k : Type u) [Field k] : regularModule k ⟶ regularModule k :=
  ModuleCat.ofHom (LinearMap.mulLeft (Ring k) (x k))

/-- Multiplication by `y` on the regular nodal-ring module. -/
@[stacks 0EH2 "multiplication by y in the ambient periodic resolution"]
abbrev mulY (k : Type u) [Field k] : regularModule k ⟶ regularModule k :=
  ModuleCat.ofHom (LinearMap.mulLeft (Ring k) (y k))

/-- Consecutive `x`-then-`y` differentials in the periodic resolution compose to zero. -/
theorem mulX_comp_mulY (k : Type u) [Field k] : mulX k ≫ mulY k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change y k * (x k * z) = 0
  rw [← mul_assoc, y_mul_x, zero_mul]

/-- Consecutive `y`-then-`x` differentials in the periodic resolution compose to zero. -/
theorem mulY_comp_mulX (k : Type u) [Field k] : mulY k ≫ mulX k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change x k * (y k * z) = 0
  rw [← mul_assoc, x_mul_y, zero_mul]

/-- Related degrees in the downward natural-number complex have opposite parity. -/
theorem ambientResolutionParity (i j : ℕ) (h : (ComplexShape.down ℕ).Rel i j) :
    Odd (i + j) := by
  have hij : j + 1 = i := h
  subst i
  exact ⟨j, by omega⟩

/-- The explicit periodic chain complex
`⋯ ⟶ A ⟶[y] A ⟶[x] A ⟶[y] A` resolving `A / (y)`. -/
@[stacks 0EH2 "ambient periodic resolution complex"]
noncomputable def ambientResolutionComplex (k : Type u) [Field k] :
    ChainComplex (ModuleCat (Ring k)) ℕ :=
  HomologicalComplex.alternatingConst (regularModule k)
    (mulX_comp_mulY k) (mulY_comp_mulX k)
    ambientResolutionParity

private theorem ambientResolution_d_one_zero (k : Type u) [Field k] :
    (ambientResolutionComplex k).d 1 0 = mulY k := by
  have h1 : ¬ Even (1 : ℕ) := by
    rintro ⟨n, hn⟩
    omega
  unfold ambientResolutionComplex
  simp [HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, h1]

private theorem ambientYX_exact (k : Type u) [Field k] :
    (ShortComplex.mk (mulY k) (mulX k) (mulY_comp_mulX k)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  exact ambientMulXKernel k z hz

private theorem ambientXY_exact (k : Type u) [Field k] :
    (ShortComplex.mk (mulX k) (mulY k) (mulX_comp_mulY k)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  exact ambientMulYKernel k z hz

private theorem ambientExactAtSucc (k : Type u) [Field k] (n : ℕ) :
    (ambientResolutionComplex k).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  by_cases hn : Even (n + 1)
  · exact (ShortComplex.exact_iff_of_iso
      (HomologicalComplex.alternatingConstScIsoEven (regularModule k)
        (mulX_comp_mulY k) (mulY_comp_mulX k) ambientResolutionParity
        (i := n + 2) (j := n + 1) (k := n) rfl rfl hn)).mpr (ambientYX_exact k)
  · exact (ShortComplex.exact_iff_of_iso
      (HomologicalComplex.alternatingConstScIsoOdd (regularModule k)
        (mulX_comp_mulY k) (mulY_comp_mulX k) ambientResolutionParity
        (i := n + 2) (j := n + 1) (k := n) rfl rfl (Nat.not_even_iff_odd.mp hn))).mpr
      (ambientXY_exact k)

/-- The quotient map at degree zero of the ambient periodic resolution. -/
@[stacks 0EH2 "ambient periodic resolution augmentation map"]
abbrev ambientQuotient (k : Type u) [Field k] : regularModule k ⟶ quotientModule k :=
  ModuleCat.ofHom (Submodule.mkQ (idealY k : Submodule (Ring k) (Ring k)))

/-- The differential entering degree zero is killed by the quotient augmentation. -/
theorem ambientAugmentationCondition (k : Type u) [Field k] :
    (ambientResolutionComplex k).d 1 0 ≫ ambientQuotient k = 0 := by
  rw [ambientResolution_d_one_zero]
  apply ModuleCat.hom_ext
  change (ambientQuotient k).hom.comp (mulY k).hom = 0
  apply LinearMap.ext
  intro z
  change Ideal.Quotient.mk (idealY k) (y k * z) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)

/-- The explicit augmentation of the ambient periodic complex to `A / (y)`. -/
@[stacks 0EH2 "ambient periodic resolution augmentation"]
noncomputable def ambientAugmentation (k : Type u) [Field k] :
    ambientResolutionComplex k ⟶
      (ChainComplex.single₀ (ModuleCat (Ring k))).obj (quotientModule k) :=
  (ChainComplex.toSingle₀Equiv (ambientResolutionComplex k) (quotientModule k)).symm
    ⟨ambientQuotient k, ambientAugmentationCondition k⟩

/-- The ambient periodic augmentation is a free resolution of `A / (y)`. -/
@[stacks 0EH2 "ambient periodic free resolution"]
theorem ambientIsFreeResolution (k : Type u) [Field k] :
    ChainComplex.IsFreeResolution (ambientAugmentation k) := by
  have hq : QuasiIso (ambientAugmentation k) := by
    constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff]
      rw [ShortComplex.quasiIso_iff_of_zeros' _ (by simp; rfl)
        (by simp; rfl) (by simp; rfl)]
      have hf0 : (ambientAugmentation k).f 0 = ambientQuotient k := by
        simp [ambientAugmentation]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        change Ring k at z
        have hzq : Ideal.Quotient.mk (idealY k) z = 0 := by
          change ((ambientAugmentation k).f 0).hom z = 0 at hz
          rw [hf0] at hz
          exact hz
        have hzmem : z ∈ idealY k := Ideal.Quotient.eq_zero_iff_mem.mp hzq
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hzmem
        refine ⟨c, ?_⟩
        change ((ambientResolutionComplex k).d 1 0).hom c = z
        rw [ambientResolution_d_one_zero]
        change y k * c = z
        simpa only [mul_comm] using hc
      · change Epi ((ambientAugmentation k).f 0)
        rw [hf0]
        exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _
        (ChainComplex.exactAt_succ_single_obj (quotientModule k) n)]
      exact ambientExactAtSucc k n
  exact { toQuasiIso := hq, termwise_free := fun n => inferInstanceAs
    (Module.Free (Ring k) (Ring k)) }

/-- The mathlib projective-resolution owner associated to the explicit ambient periodic
resolution. -/
@[stacks 0EH2 "ambient periodic projective resolution"]
noncomputable def ambientProjectiveResolution (k : Type u) [Field k] :
    ProjectiveResolution (quotientModule k) :=
  { complex := ambientResolutionComplex k
    projective n := by
      change Projective (regularModule k)
      infer_instance
    π := ambientAugmentation k
    quasiIso := (ambientIsFreeResolution k).toQuasiIso }

end IadicFiniteModuleSystem.Ext.Nodal
