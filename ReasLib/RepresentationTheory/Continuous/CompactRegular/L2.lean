module

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The unitary left regular representation on L²

The action is precomposition by `x ↦ g⁻¹ * x`, on actual `Lp` equivalence
classes, rather than on continuous functions with the supremum norm.
The algebraic construction works for any group with an invariant Borel measure.
For compact Hausdorff groups and Haar measure it is jointly continuous; in
particular this applies to every normalized Haar measure on a compact abelian
group. Neither commutativity nor normalization is needed for these conclusions.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ReasLib.CompactRegular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

section Invariant

variable (μ : Measure G) [μ.IsMulLeftInvariant]

/-- Left translation on L², with its explicit inverse given by translation by `g⁻¹`. -/
def regularL2 (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := DomMulAct.mk (g⁻¹) • f
  invFun f := DomMulAct.mk g • f
  left_inv f := by simp [← mul_smul]
  right_inv f := by simp [← mul_smul]
  map_add' f h := smul_add _ f h
  map_smul' c f := smul_comm _ c f
  norm_map' f := DomMulAct.norm_smul_Lp _ f

/-- The vector formula is almost everywhere, as required for L² classes. -/
theorem regularL2_ae (g : G) (f : Lp ℂ 2 μ) :
    regularL2 μ g f =ᵐ[μ] fun x => f (g⁻¹ * x) :=
  DomMulAct.smul_Lp_ae_eq _ f

/-- The formula on a vector specified by a measurable square-integrable representative. -/
theorem regularL2_toLp (g : G) {f : G → ℂ} (hf : MemLp f 2 μ) :
    regularL2 μ g (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_smul g⁻¹ μ)).toLp
        (fun x => f (g⁻¹ * x)) :=
  DomMulAct.mk_smul_toLp g⁻¹ hf

@[simp] theorem regularL2_one (f : Lp ℂ 2 μ) : regularL2 μ 1 f = f := by
  simp [regularL2]

@[simp] theorem regularL2_mul (g h : G) (f : Lp ℂ 2 μ) :
    regularL2 μ (g * h) f = regularL2 μ g (regularL2 μ h f) := by
  simp [regularL2, mul_inv_rev, DomMulAct.mk_mul, mul_smul]

@[simp] theorem regularL2_norm (g : G) (f : Lp ℂ 2 μ) :
    ‖regularL2 μ g f‖ = ‖f‖ := (regularL2 μ g).norm_map f

/-- The regular representation, bundled as a homomorphism into unitary operators.
On a complex Hilbert space a surjective linear isometry is unitary. -/
def regularL2Hom : G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun := regularL2 μ
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    exact regularL2_one μ f
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    exact regularL2_mul μ g h f

@[simp] theorem regularL2Hom_apply (g : G) (f : Lp ℂ 2 μ) :
    regularL2Hom μ g f = regularL2 μ g f := rfl

end Invariant

section Compact

variable [CompactSpace G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Joint continuity of left translation on L² for any Haar measure on a compact group. -/
theorem continuous_regularL2 :
    Continuous (fun p : G × Lp ℂ 2 μ => regularL2 μ p.1 p.2) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact (DomMulAct.continuous_mk.comp continuous_fst.inv).smul continuous_snd

/-- Strong continuity: every L² vector has a continuous orbit map. -/
theorem stronglyContinuous_regularL2 (f : Lp ℂ 2 μ) :
    Continuous (fun g : G => regularL2Hom μ g f) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  change Continuous (fun g : G => DomMulAct.mk (g⁻¹) • f)
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

end Compact

end ReasLib.CompactRegular
