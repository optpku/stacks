module

public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel.Opcycles
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat boundary cokernels from Tor-amplitude

The canonical homological object is `E.opcycles a`.  This leaf proves the module-category
flat-cokernel criterion by a tensor diagram chase and exposes the source-facing differential
cokernel only through the canonical `opcyclesIsoCokernel` comparison.

@stack 0653
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.FlatCokernel

variable {R : Type u} [CommRing R]

/-- The algebraic flat-cokernel criterion. Only the last term needs to be flat.
The proof uses right exactness of tensor and a diagram chase, independently of the abstract
categorical flat-cokernel criterion. -/
theorem flat_range_quotient_of_tensor_exact
    (S : ShortComplex (ModuleCat R))
    (h₃ : Module.Flat R S.X₃)
    (hExact : ∀ M : ModuleCat R, (S.map (tensorRight M)).Exact) :
    Module.Flat R (S.X₃ ⧸ LinearMap.range S.g.hom) := by
  letI := h₃
  let q := (LinearMap.range S.g.hom).mkQ
  have hq := LinearMap.exact_map_mkQ_range S.g.hom
  have hqsurj := Submodule.mkQ_surjective (LinearMap.range S.g.hom)
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro N P _ _ _ _ j hj
  let p := (LinearMap.range j).mkQ
  have hp := LinearMap.exact_map_mkQ_range j
  have hpsurj := Submodule.mkQ_surjective (LinearMap.range j)
  apply (injective_iff_map_eq_zero (j.lTensor _)).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hqsurj x
  have hy : q.rTensor P (j.lTensor S.X₃ y) = 0 := by
    simpa only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor] using hx
  obtain ⟨z, hz⟩ := (rTensor_exact P hq hqsurj _).mp hy
  have hz0 : S.g.hom.rTensor (P ⧸ LinearMap.range j) (p.lTensor S.X₂ z) = 0 := by
    calc
      _ = p.lTensor S.X₃ (S.g.hom.rTensor P z) := by
        simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          LinearMap.rTensor_comp_lTensor]
      _ = p.lTensor S.X₃ (j.lTensor S.X₃ y) := by rw [hz]
      _ = 0 := (lTensor_exact S.X₃ hp hpsurj).apply_apply_eq_zero y
  have ht : Function.Exact (S.f.hom.rTensor (P ⧸ LinearMap.range j))
      (S.g.hom.rTensor (P ⧸ LinearMap.range j)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hExact (ModuleCat.of R (P ⧸ LinearMap.range j)))
  obtain ⟨w, hw⟩ := (ht _).mp hz0
  obtain ⟨v, hv⟩ := LinearMap.lTensor_surjective S.X₁ hpsurj w
  have hzv : p.lTensor S.X₂ (z - S.f.hom.rTensor P v) = 0 := by
    rw [map_sub]
    have hc : p.lTensor S.X₂ (S.f.hom.rTensor P v) =
        S.f.hom.rTensor (P ⧸ LinearMap.range j) (p.lTensor S.X₁ v) := by
      simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [hc, hv, hw, sub_self]
  obtain ⟨t, ht⟩ := (lTensor_exact S.X₂ hp hpsurj _).mp hzv
  have hgt : j.lTensor S.X₃ (S.g.hom.rTensor N t) = j.lTensor S.X₃ y := by
    calc
      _ = S.g.hom.rTensor P (j.lTensor S.X₂ t) := by
        simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          LinearMap.rTensor_comp_lTensor]
      _ = S.g.hom.rTensor P (z - S.f.hom.rTensor P v) := by rw [ht]
      _ = S.g.hom.rTensor P z := by
        rw [map_sub]
        have hgf : S.g.hom.comp S.f.hom = 0 :=
          ModuleCat.hom_ext_iff.mp S.zero
        simp only [← LinearMap.rTensor_comp_apply, hgf, LinearMap.rTensor_zero,
          LinearMap.zero_apply, sub_zero]
      _ = _ := hz
  have hyt : S.g.hom.rTensor N t = y :=
    Module.Flat.lTensor_preserves_injective_linearMap j hj hgt
  rw [← hyt]
  exact (rTensor_exact N hq hqsurj).apply_apply_eq_zero t

/-- Stacks `0653`: exactness after tensoring a termwise-flat complex makes its degree-`a` opcycles flat. -/
@[stacks 0653 "flat opcycles from tensor exactness"]
theorem ofExactAtTensorSingle
    (E : CochainComplex (ModuleCat R) ℤ) (a : ℤ)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hExact : ∀ M : ModuleCat R,
      ((E.sc (a - 1)).map (tensorRight M)).Exact) :
    Module.Flat R (E.opcycles a) := by
  have hmodule (i : ℤ) : Module.Flat R (E.X i) := by
    exact (Module.Flat.iff_preservesFiniteLimits_tensorRight _).mpr (hFlat i).exact_tensor.1
  have hq := flat_range_quotient_of_tensor_exact (E.sc (a - 1))
    (hmodule _) hExact
  have hq' : Module.Flat R (E.X a ⧸ LinearMap.range (E.d (a - 1) a).hom) := by
    change Module.Flat R
      (E.X ((ComplexShape.up ℤ).next (a - 1)) ⧸
        LinearMap.range (E.d (a - 1) ((ComplexShape.up ℤ).next (a - 1))).hom) at hq
    have hn : (ComplexShape.up ℤ).next (a - 1) = a :=
      (ComplexShape.up ℤ).next_eq' (by simp)
    rw [hn] at hq
    exact hq
  letI := hq'
  exact Module.Flat.of_linearEquiv
    ((E.opcyclesIsoCokernel a) ≪≫
      ModuleCat.cokernelIsoRangeQuotient (E.d (a - 1) a)).toLinearEquiv

/-- Stacks `0653`: a bounded-above termwise-flat representative with lower Tor-amplitude bound `a` has flat
opcycles in degree `a`. -/
@[stacks 0653 "flat opcycles from a lower Tor bound"]
theorem ofTorAmplitudeGE
    (E : CochainComplex (ModuleCat R) ℤ) (a : ℤ)
    (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hTor : HasTorAmplitudeGE R (DerivedCategory.Q.obj E) a) :
    Module.Flat R (E.opcycles a) := by
  exact ofExactAtTensorSingle E a hFlat
    (CategoryTheory.ModuleCat.exact_tensorSegment_of_lowerTor E a hbounded hFlat hTor)
/- Proof strategy: use `hTor` to obtain exactness of the tensorized three-term segment below `a`,
then invoke `ofExactAtTensorSingle`.  The bounded-above hypothesis supplies the K-flat
representative comparison used to read derived tensor homology from `E`. -/

/- The opcycles conclusion is canonical at the homological-complex layer.  This companion keeps
the source-facing incoming-differential cokernel available without making downstream users repeat
the categorical flatness transport. -/

/-- Stacks `0653`: a lower Tor-amplitude bound makes the incoming differential cokernel flat. -/
@[stacks 0653 "flat differential cokernel from a lower Tor bound"]
theorem ofTorAmplitudeGE_cokernel
    (E : CochainComplex (ModuleCat R) ℤ) (a : ℤ)
    (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hTor : HasTorAmplitudeGE R (DerivedCategory.Q.obj E) a) :
    Module.Flat R (E.differentialCokernel a) := by
  letI := ofTorAmplitudeGE E a hbounded hFlat hTor
  exact Module.Flat.of_linearEquiv (E.opcyclesIsoCokernel a).symm.toLinearEquiv
/- Proof strategy: apply ofTorAmplitudeGE to obtain flatness of E.opcycles a, transport
categorical flatness through E.opcyclesIsoCokernel a, and convert back with
ModuleCat.isFlat_iff_module_flat. -/

/-- Lemma 15.67.2 (Stacks `0653`): a bounded-above termwise-flat complex with Tor-amplitude in
`[a, b]` has flat incoming-differential cokernel in degree `a`. -/
@[stacks 0653 "flat differential cokernel from finite Tor amplitude"]
theorem ofTorAmplitudeIn_cokernel
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hTor : HasTorAmplitudeIn R (DerivedCategory.Q.obj E) a b) :
    Module.Flat R (E.differentialCokernel a) :=
  ofTorAmplitudeGE_cokernel E a hbounded hFlat hTor.1
/- Proof strategy: first use `HasTorAmplitudeIn.hasTorAmplitudeGE`, then invoke
`ofTorAmplitudeGE_cokernel`; equivalently, transport the canonical opcycles conclusion across
`E.opcyclesIsoCokernel a`. -/

/-- Stacks `0653`: the canonical homological conclusion is flatness of opcycles; the differential-cokernel form is
obtained through `opcyclesIsoCokernel`. -/
@[stacks 0653 "flat opcycles from finite Tor amplitude"]
theorem ofTorAmplitudeIn
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hTor : HasTorAmplitudeIn R (DerivedCategory.Q.obj E) a b) :
    Module.Flat R (E.opcycles a) :=
  ofTorAmplitudeGE E a hbounded hFlat hTor.1
/- Proof strategy: extract the lower bound from `hTor` and apply `ofTorAmplitudeGE`. -/

end CategoryTheory.DerivedCategory.FlatCokernel
