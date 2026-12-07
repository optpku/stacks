module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Reduction
public import ReasLib.Algebra.Homology.HomologicalComplex.Bockstein
public import ReasLib.LinearAlgebra.ProductRange

/-!
# The reduced coordinate pair of the integer-indexed eta complex

In divided-differential coordinates, the source term of the Berthelot-Ogus eta complex consists
of `x` such that `d x = f • y`.  Modulo `f`, the canonical pair is therefore

`x ↦ (x, y) : eta(f, K)^i / f ⟶ K^i / f × K^(i + 1) / f`.

These two target factors are the coordinate forms of
`f^i K^i / f^(i + 1) K^i` and `f^(i + 1) K^(i + 1) / f^(i + 2) K^(i + 1)`.
This formulation works uniformly in every integer degree.

@stack 0F7W
@stack 0F7Z
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int.Pair

open scoped ModuleCat.Algebra

variable {A : Type u} [CommRing A]

/-- The divided-coordinate pair `(1, d / f)` under the single degree-local regularity
hypothesis needed to divide the differential. -/
@[stacks 0F7W "degree-local divided-coordinate eta pair"]
noncomputable def linearOfRegular
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hnext : IsSMulRegular (K.X (i + 1)) f) :
    Int.term f K i →ₗ[A] K.X i × K.X (i + 1) :=
  LinearMap.prod (Int.term f K i).subtype
    (Int.divideLinear f K i hnext)

/-- Evaluation of the degree-local divided-coordinate pair. -/
@[simp]
theorem linearOfRegular_apply
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hnext : IsSMulRegular (K.X (i + 1)) f) (x : Int.term f K i) :
    linearOfRegular f K i hnext x =
      ((Int.term f K i).subtype x, Int.divideLinear f K i hnext x) := rfl

/-- The degree-local divided-coordinate pair is injective. -/
theorem linearOfRegular_injective
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hnext : IsSMulRegular (K.X (i + 1)) f) :
    Function.Injective (linearOfRegular f K i hnext) := by
  intro x y h
  exact Subtype.ext (congrArg Prod.fst h)

/-- The divided-coordinate pair with a source-facing termwise regularity proof. -/
@[stacks 0F7W "source-facing divided-coordinate eta pair"]
noncomputable def pairLinear
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : Int.IsTermwiseTorsionFree f K) :
    Int.term f K i →ₗ[A] K.X i × K.X (i + 1) :=
  linearOfRegular f K i (hK.degree (i + 1))

/-- Evaluation of the divided-coordinate pair records the eta element and its divided
differential. -/
@[simp]
theorem pairLinear_apply
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : Int.IsTermwiseTorsionFree f K) (x : Int.term f K i) :
    pairLinear f K i hK x =
      ((Int.term f K i).subtype x,
        Int.divideLinear f K i (hK.degree (i + 1)) x) := rfl

/-- The divided-coordinate eta pair is injective. -/
theorem pairLinear_injective
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : Int.IsTermwiseTorsionFree f K) :
    Function.Injective (pairLinear f K i hK) := by
  exact linearOfRegular_injective f K i (hK.degree (i + 1))

/-- The source-facing divided-coordinate eta pair is a monomorphism in `ModuleCat`. -/
theorem pairLinear_mono
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : Int.IsTermwiseTorsionFree f K) :
    Mono (ModuleCat.ofHom (pairLinear f K i hK)) := by
  exact (ModuleCat.mono_iff_injective _).mpr (pairLinear_injective f K i hK)

/-- The divided-coordinate pair on the canonical regular domain.  This is the preferred
downstream interface; the regularity proof is carried by `K`. -/
@[stacks 0F7W "divided-coordinate pair on the integer eta domain"]
noncomputable def linear (f : A) (K : Int.Domain f) (i : ℤ) :
    Int.term f K.obj i →ₗ[A] K.obj.X i × K.obj.X (i + 1) :=
  linearOfRegular f K.obj i (K.property.degree (i + 1))

/-- Evaluation of the canonical-domain pair records the eta element and its divided
differential. -/
@[simp]
theorem linear_apply (f : A) (K : Int.Domain f) (i : ℤ) (x : Int.term f K.obj i) :
    linear f K i x =
      ((Int.term f K.obj i).subtype x,
        Int.divideLinear f K.obj i (K.property.degree (i + 1)) x) := rfl

/-- The divided-coordinate pair is injective on every object of the regular domain. -/
theorem linear_injective (f : A) (K : Int.Domain f) (i : ℤ) :
    Function.Injective (linear f K i) := by
  exact linearOfRegular_injective f K.obj i (K.property.degree (i + 1))

/-- The divided-coordinate pair on the regular domain is a monomorphism in `ModuleCat`. -/
@[stacks 0F7W "monomorphism of the divided-coordinate eta pair"]
instance linear_mono (f : A) (K : Int.Domain f) (i : ℤ) :
    Mono (ModuleCat.ofHom (linear f K i)) := by
  exact (ModuleCat.mono_iff_injective _).mpr (linear_injective f K i)

end CochainComplex.BerthelotOgus.Int.Pair

namespace CochainComplex.BerthelotOgus.Int.Reduction.Pair

open scoped ModuleCat.Algebra

variable {A : Type u} [CommRing A]

/-- The second coordinate of the reduced eta pair, obtained by dividing the differential by `f`
and then reducing modulo `(f)`. -/
@[stacks 0F7Z "second coordinate of the reduced eta pair"]
noncomputable def nextLinear
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) :
    (complex f K hK).X i →ₗ[A ⧸ principalIdeal f] (ambientComplex f K).X (i + 1) :=
  LinearMap.IdealQuotient.map (Int.divideLinear f K i (hK.degree (i + 1))) (principalIdeal f)

/-- On quotient generators, the second coordinate is represented by the divided differential. -/
theorem nextLinear_mk
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) (x : Int.term f K i) :
    nextLinear f K i hK (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Int.divideLinear f K i (hK.degree (i + 1)) x) := by
  exact LinearMap.IdealQuotient.map_mk _ _ x

/-- The reduced coordinate pair `(1, d / f)` of the integer-indexed eta complex. -/
@[stacks 0F7Z "reduced divided-coordinate eta pair"]
noncomputable def pairLinear
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) :
    (complex f K hK).X i →ₗ[A ⧸ principalIdeal f]
      (ambientComplex f K).X i × (ambientComplex f K).X (i + 1) :=
  LinearMap.prod (quotientLinear f K i hK) (nextLinear f K i hK)

/-- The first coordinate of the reduced eta pair is the reduced term inclusion. -/
@[simp]
theorem fst_comp_pairLinear
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) :
    (LinearMap.fst (A ⧸ principalIdeal f) _ _).comp (pairLinear f K i hK) =
      quotientLinear f K i hK := by
  ext x
  rfl

/-- The second coordinate of the reduced eta pair is the divided differential modulo `f`. -/
@[simp]
theorem snd_comp_pairLinear
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) :
    (LinearMap.snd (A ⧸ principalIdeal f) _ _).comp (pairLinear f K i hK) =
      nextLinear f K i hK := by
  ext x
  rfl

/-- On a quotient generator, the reduced eta pair is represented by the element and its divided
differential. -/
theorem pairLinear_mk
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) (x : Int.term f K i) :
    pairLinear f K i hK (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ((Int.term f K i).subtype x),
        Submodule.Quotient.mk (Int.divideLinear f K i (hK.degree (i + 1)) x)) := by
  exact Prod.ext (LinearMap.IdealQuotient.map_mk _ _ x)
    (nextLinear_mk f K i hK x)

/-- The reduced pair detects a reduced eta term: if both its underlying element and divided
differential vanish modulo `f`, then the eta term itself is divisible by `f` inside the eta
submodule. -/
theorem pairLinear_injective
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K) :
    Function.Injective (pairLinear f K i hK) := by
  have hzero : ∀ x, pairLinear f K i hK x = 0 → x = 0 := by
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro x hx
    change Int.term f K i at x
    rw [pairLinear_mk] at hx
    have hx₁ := congrArg Prod.fst hx
    have hx₂ := congrArg Prod.snd hx
    change Submodule.Quotient.mk (x : K.X i) = 0 at hx₁
    change Submodule.Quotient.mk
      (Int.divideLinear f K i (hK.degree (i + 1)) x) = 0 at hx₂
    have hxmem := (Submodule.Quotient.mk_eq_zero _).mp hx₁
    have hymem := (Submodule.Quotient.mk_eq_zero _).mp hx₂
    simp only [principalIdeal, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hxmem hymem
    obtain ⟨z, hz⟩ := hxmem
    obtain ⟨w, hw⟩ := hymem
    have hd : K.d i (i + 1) z = Int.divideLinear f K i (hK.degree (i + 1)) x := by
      apply hK.degree (i + 1)
      change f • K.d i (i + 1) z =
        f • Int.divideLinear f K i (hK.degree (i + 1)) x
      rw [← _root_.map_smul, hz, Int.divide_spec]
    have hzmem : z ∈ Int.term f K i := by
      change K.d i (i + 1) z ∈ LinearMap.range (LinearMap.lsmul A (K.X (i + 1)) f)
      exact ⟨w, hw.trans hd.symm⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simp only [principalIdeal, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact ⟨⟨z, hzmem⟩, Subtype.ext hz⟩
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hxy, sub_self]

/-- The reduced coordinate pair on the canonical regular domain.  This is the preferred
downstream interface. -/
@[stacks 0F7Z "reduced coordinate pair on the integer eta domain"]
noncomputable def linear (f : A) (K : Int.Domain f) (i : ℤ) :
    (complex f K.obj K.property).X i →ₗ[A ⧸ principalIdeal f]
      (ambientComplex f K.obj).X i × (ambientComplex f K.obj).X (i + 1) :=
  pairLinear f K.obj i K.property

/-- The first coordinate of the canonical-domain reduced pair is the reduced term
inclusion. -/
@[simp]
theorem fst_comp_linear (f : A) (K : Int.Domain f) (i : ℤ) :
    (LinearMap.fst (A ⧸ principalIdeal f) _ _).comp (linear f K i) =
      quotientLinear f K.obj i K.property := by
  exact fst_comp_pairLinear f K.obj i K.property

/-- The second coordinate of the canonical-domain reduced pair is the divided differential
modulo `f`. -/
@[simp]
theorem snd_comp_linear (f : A) (K : Int.Domain f) (i : ℤ) :
    (LinearMap.snd (A ⧸ principalIdeal f) _ _).comp (linear f K i) =
      nextLinear f K.obj i K.property := by
  exact snd_comp_pairLinear f K.obj i K.property

/-- Evaluation of the canonical-domain reduced pair on a quotient generator. -/
theorem linear_mk (f : A) (K : Int.Domain f) (i : ℤ) (x : Int.term f K.obj i) :
    linear f K i (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ((Int.term f K.obj i).subtype x),
        Submodule.Quotient.mk
          (Int.divideLinear f K.obj i (K.property.degree (i + 1)) x)) := by
  exact pairLinear_mk f K.obj i K.property x

/-- The reduced coordinate pair is injective on every object of the regular domain. -/
theorem linear_injective (f : A) (K : Int.Domain f) (i : ℤ) :
    Function.Injective (linear f K i) := by
  exact pairLinear_injective f K.obj i K.property

/-- Surjectivity on cycles from `K / (f)^2 K` to `K / fK` makes the range of the reduced eta pair
the product of its two coordinate ranges. -/
theorem pairLinear_rangeIsProduct_of_cyclesLift
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K)
    (hcycles : Bockstein.CyclesLift f K i) :
    (pairLinear f K i hK).rangeIsProduct := by
  have hsep : ∀ x, ∃ y, pairLinear f K i hK y =
      (quotientLinear f K i hK x, 0) := by
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro x
    change Int.term f K i at x
    let D := Bockstein.modF f K
    let E := Bockstein.modFSq f K
    let g := D.d i (i + 1)
    let k : ModuleCat.of A g.hom.ker ⟶ D.X i := ModuleCat.ofHom g.hom.ker.subtype
    have hk : k ≫ D.d i (i + 1) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact z.property
    let l := D.liftCycles' k (i + 1) (by rfl) hk
    have hx : g (Submodule.Quotient.mk (x : K.X i)) = 0 := by
      change Submodule.Quotient.mk (K.d i (i + 1) x) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change K.d i (i + 1) x ∈ principalIdeal f • (⊤ : Submodule A (K.X (i + 1)))
      simp only [principalIdeal, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      exact ⟨_, Int.divide_spec f K i (hK.degree (i + 1)) x⟩
    let c : D.cycles i := l ⟨Submodule.Quotient.mk (x : K.X i), hx⟩
    obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective
      (HomologicalComplex.cyclesMap (Bockstein.reduction f K) i)).mp hcycles c
    have hc : D.iCycles i c = Submodule.Quotient.mk (x : K.X i) := by
      exact congrArg (fun φ : ModuleCat.of A g.hom.ker ⟶ D.X i =>
        φ ⟨Submodule.Quotient.mk (x : K.X i), hx⟩)
        (D.liftCycles_i k (i + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) hk)
    have hred : (Bockstein.reduction f K).f i (E.iCycles i b) =
        Submodule.Quotient.mk (x : K.X i) := by
      calc
        _ = D.iCycles i (HomologicalComplex.cyclesMap (Bockstein.reduction f K) i b) :=
          (congrArg (fun φ => (φ : E.cycles i ⟶ D.X i) b)
            (HomologicalComplex.cyclesMap_i (Bockstein.reduction f K) i)).symm
        _ = _ := by rw [hb, hc]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective
      (Bockstein.squareIdeal f • (⊤ : Submodule A (K.X i))) (E.iCycles i b)
    have hdy : Submodule.Quotient.mk (K.d i (i + 1) y) =
        (0 : E.X (i + 1)) := by
      change E.d i (i + 1) (Submodule.Quotient.mk y) = 0
      rw [hy]
      exact congrArg (fun φ : E.cycles i ⟶ E.X (i + 1) => φ b)
        (E.iCycles_d i (i + 1))
    have hdy_mem := (Submodule.Quotient.mk_eq_zero _).mp hdy
    have hdy_div : ∃ w : K.X (i + 1), f • (f • w) = K.d i (i + 1) y := by
      simp only [Bockstein.squareIdeal, principalPowerIdeal, principalIdeal,
        Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        pow_two, mul_smul] at hdy_mem
      obtain ⟨v, ⟨w, hw⟩, hv⟩ := hdy_mem
      exact ⟨w, by rw [hw]; exact hv⟩
    obtain ⟨w, hw⟩ := hdy_div
    have hymem : y ∈ Int.term f K i := by
      exact ⟨f • w, hw⟩
    let y' : Int.term f K i := ⟨y, hymem⟩
    refine ⟨Submodule.Quotient.mk y', ?_⟩
    rw [pairLinear_mk]
    apply Prod.ext
    · change (Submodule.Quotient.mk y : D.X i) = Submodule.Quotient.mk (x : K.X i)
      have hred' := hred
      rw [← hy] at hred'
      exact hred'
    · change Submodule.Quotient.mk (Int.divideLinear f K i (hK.degree (i + 1)) y') = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      simp only [principalIdeal, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      refine ⟨w, ?_⟩
      apply hK.degree (i + 1)
      change f • (f • w) = f • Int.divideLinear f K i (hK.degree (i + 1)) y'
      exact hw.trans (Int.divide_spec f K i (hK.degree (i + 1)) y').symm
  apply le_antisymm
  · rintro p ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  · intro p hp
    obtain ⟨a, ha⟩ := hp.1
    obtain ⟨b, hb⟩ := hp.2
    obtain ⟨a', ha'⟩ := hsep a
    obtain ⟨b', hb'⟩ := hsep b
    refine ⟨a' + (b - b'), ?_⟩
    rw [_root_.map_add, _root_.map_sub, ha', hb']
    apply Prod.ext
    · change quotientLinear f K i hK a +
        ((pairLinear f K i hK b).1 - quotientLinear f K i hK b) = p.1
      change quotientLinear f K i hK a = p.1 at ha
      change quotientLinear f K i hK a +
        (quotientLinear f K i hK b - quotientLinear f K i hK b) = p.1
      simpa only [sub_self, add_zero] using ha
    · change (pairLinear f K i hK b).2 = p.2 at hb
      change 0 + ((pairLinear f K i hK b).2 - 0) = p.2
      simpa only [zero_add, sub_zero] using hb

/-- The reduced eta pair identifies its source with a product of submodules whenever cycles lift
from reduction modulo `(f)^2` to reduction modulo `(f)`. -/
theorem pairLinear_identifiesWithProdSubmodules
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hK : IsTermwiseTorsionFree f K)
    (hcycles : Bockstein.CyclesLift f K i) :
    (pairLinear f K i hK).identifiesWithProdSubmodules := by
  exact ⟨_, _, pairLinear_injective f K i hK,
    pairLinear_rangeIsProduct_of_cyclesLift f K i hK hcycles⟩

/-- Cycles lifting modulo `f` makes the range of the canonical-domain reduced pair a
product. -/
theorem rangeIsProduct_of_cyclesLift
    (f : A) (K : Int.Domain f) (i : ℤ) (hcycles : Bockstein.CyclesLift f K.obj i) :
    (linear f K i).rangeIsProduct := by
  exact pairLinear_rangeIsProduct_of_cyclesLift f K.obj i K.property hcycles

/-- Cycles lifting modulo `f` identifies the canonical-domain reduced pair with the product of
its coordinate ranges. -/
theorem identifiesWithProdSubmodules
    (f : A) (K : Int.Domain f) (i : ℤ) (hcycles : Bockstein.CyclesLift f K.obj i) :
    (linear f K i).identifiesWithProdSubmodules := by
  exact pairLinear_identifiesWithProdSubmodules f K.obj i K.property hcycles

/-- Lemma 15.96.8, tag `0F7Z`: for a nonzerodivisor acting regularly termwise, surjectivity on
reduced cycles makes the canonical reduced eta pair identify its source with a product of
submodules of its two target factors. -/
@[stacks 0F7Z "product decomposition for the reduced Berthelot-Ogus eta pair"]
theorem pairLinear_identifiesWithProdSubmodules_of_nonZeroDivisor
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    (hf : f ∈ nonZeroDivisors A) (hK : IsTermwiseTorsionFree f K)
    (hcycles : Bockstein.CyclesLift f K i) :
    (pairLinear f K i hK).identifiesWithProdSubmodules := by
  exact pairLinear_identifiesWithProdSubmodules f K i hK hcycles

end CochainComplex.BerthelotOgus.Int.Reduction.Pair
