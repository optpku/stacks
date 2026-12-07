module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.RegularLocalRing.Parameters
import Mathlib.Tactic.CrossRefAttribute

/-!
# Power Series Coordinates from Regular Parameters

Regular systems of parameters define coordinate changes in finite-variable power series rings.
Over a field this is ordinary substitution.  Over a Cohen ring, evaluation uses the
maximal-ideal-adic topology on the coefficient ring.

@stack 07NM
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

universe u

namespace MvPowerSeries

/-- A series vanishing after a finite set of variables is put to zero belongs to their ideal. -/
theorem mem_span_X_of_coeff_zero {R σ : Type*} [CommRing R]
    (s : Finset σ) (f : MvPowerSeries σ R)
    (hf : ∀ d, (∀ i ∈ s, d i = 0) → coeff d f = 0) :
    f ∈ Ideal.span (X '' (s : Set σ)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hzero : f = 0 := by
      ext d
      exact hf d (by simp)
    simp [hzero]
  | @insert a s ha ih =>
    let g : MvPowerSeries σ R := fun d ↦ if d a = 0 then coeff d f else 0
    have hg : g ∈ Ideal.span (X '' (s : Set σ)) := by
      apply ih g
      intro d hd
      by_cases hda : d a = 0
      · simpa [coeff_apply, g, hda] using hf d (by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hda
          · exact hd i hi)
      · simp [coeff_apply, g, hda]
    have hdiv : X a ∣ f - g := by
      apply X_dvd_iff.mpr
      intro d hd
      simp [map_sub, coeff_apply, g, hd]
    have hsub : f - g ∈ Ideal.span (X '' (↑(insert a s) : Set σ)) :=
      Ideal.mem_of_dvd _ hdiv (Ideal.subset_span ⟨a, by simp, rfl⟩)
    have hle : Ideal.span ((X (R := R)) '' (s : Set σ)) ≤
        Ideal.span (X '' (↑(insert a s) : Set σ)) :=
      Ideal.span_mono (Set.image_mono (by intro x hx; simp_all))
    simpa using Ideal.add_mem _ hsub (hle hg)

/-- Killing the complement of an embedding kills exactly its variable ideal when that
complement is finite. -/
theorem ker_killCompl_of_finite_compl {R σ τ : Type*} [CommRing R]
    (j : τ ↪ σ) (s : Finset σ) (hs : ∀ i, i ∈ s ↔ i ∉ Set.range j) :
    RingHom.ker (killCompl (R := R) j).toRingHom = Ideal.span (X '' (s : Set σ)) := by
  classical
  apply le_antisymm
  · intro f hf
    apply mem_span_X_of_coeff_zero s f
    intro d hd
    have hr : d ∈ Set.range (Finsupp.embDomain j) := by
      rw [Finsupp.mem_range_embDomain_iff]
      intro i hi
      by_contra h
      exact (Finsupp.mem_support_iff.mp hi) (hd i ((hs i).mpr h))
    obtain ⟨d', rfl⟩ := hr
    have hcoeff := congrArg (coeff d') hf
    simpa [coeff_killCompl] using hcoeff
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact killCompl_X_eq_zero ((hs i).mp hi)

/-- The quotient by the variables outside an embedding is the power series algebra on
its range; its inverse is induced by renaming. -/
theorem exists_quotient_span_X_algEquiv {R σ τ : Type*} [CommRing R]
    (j : τ ↪ σ) (s : Finset σ) (hs : ∀ i, i ∈ s ↔ i ∉ Set.range j) :
    ∃ e : (MvPowerSeries σ R ⧸ Ideal.span (X '' (s : Set σ))) ≃ₐ[R]
        MvPowerSeries τ R,
      ∀ i, e (Ideal.Quotient.mk _ (X (j i))) = X i := by
  let e := (Ideal.quotientEquivAlgOfEq R (ker_killCompl_of_finite_compl (R := R) j s hs).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse
      (fun f ↦ killCompl_rename_app (R := R) (e := j) f))
  refine ⟨e, ?_⟩
  intro i
  simp only [e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact killCompl_X (e := j) i

/-- Transport the explicit coordinate quotient through a supplied change of coordinates. -/
theorem exists_quotientAlgEquiv_of_coordinates {R : Type*} [CommRing R] [IsLocalRing R]
    {n r : ℕ} (h : r ≤ n) (w : Fin n → maximalIdeal (MvPowerSeries (Fin n) R))
    (e : MvPowerSeries (Fin n) R ≃ₐ[R] MvPowerSeries (Fin n) R)
    (he : ∀ i, e (X i) = (w i : MvPowerSeries (Fin n) R))
    (z : Fin r → maximalIdeal (MvPowerSeries (Fin n) R))
    (hz : ∀ i, w (Fin.castLE h i) = z i) :
    ∃ y : Fin (n - r) → maximalIdeal (MvPowerSeries (Fin n) R),
      ∃ q : (MvPowerSeries (Fin n) R ⧸ parameterIdeal z) ≃ₐ[R]
          MvPowerSeries (Fin (n - r)) R,
        ∀ i, q (Ideal.Quotient.mk _ (y i : MvPowerSeries (Fin n) R)) = X i := by
  classical
  let j : Fin (n - r) ↪ Fin n :=
    ⟨fun i ↦ ⟨r + i.val, by omega⟩, by
      intro i k hik
      apply Fin.ext
      have := congrArg Fin.val hik
      dsimp at this
      omega⟩
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE h : Fin r → Fin n)
  have hs : ∀ i, i ∈ s ↔ i ∉ Set.range j := by
    intro i
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨k, hki⟩ ⟨t, hti⟩
      have hk := congrArg Fin.val hki
      have ht := congrArg Fin.val hti
      dsimp [j] at hk ht
      omega
    · intro hi
      have hir : i.val < r := by
        by_contra hri
        apply hi
        refine ⟨⟨i.val - r, by omega⟩, ?_⟩
        apply Fin.ext
        dsimp [j]
        omega
      exact ⟨⟨i.val, hir⟩, Fin.ext rfl⟩
  let I : Ideal (MvPowerSeries (Fin n) R) := Ideal.span (X '' (s : Set (Fin n)))
  have hset : e '' (X '' (s : Set (Fin n))) =
      Set.range (fun i ↦ (z i : MvPowerSeries (Fin n) R)) := by
    ext f
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i, by simp [he, hz]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨X (Fin.castLE h i), ⟨Fin.castLE h i, ?_, rfl⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · simp [he, hz]
  have hmap : parameterIdeal z = I.map e.toRingHom := by
    change Ideal.span _ = (Ideal.span _).map _
    rw [Ideal.map_span]
    exact congrArg Ideal.span hset.symm
  obtain ⟨q, hq⟩ := exists_quotient_span_X_algEquiv (R := R) j s hs
  let eQ := Ideal.quotientEquivAlg I (parameterIdeal z) e hmap
  refine ⟨fun i ↦ w (j i), eQ.symm.trans q, ?_⟩
  intro i
  have hXi : eQ (Ideal.Quotient.mk I (X (j i))) =
      Ideal.Quotient.mk (parameterIdeal z) (w (j i) : MvPowerSeries (Fin n) R) := by
    change Ideal.Quotient.mk _ (e (X (j i))) = _
    rw [he]
  change q (eQ.symm (Ideal.Quotient.mk _ (w (j i) : MvPowerSeries (Fin n) R))) = X i
  rw [← hXi, AlgEquiv.symm_apply_apply]
  exact hq i


section Field

variable {K : Type u} [Field K] {n : ℕ}

local notation "P" => MvPowerSeries (Fin n) K

/-- A series in the maximal ideal of a power series ring over a field has zero constant
coefficient. -/
theorem constantCoeff_eq_zero_of_mem_maximalIdeal (y : maximalIdeal P) :
    constantCoeff (y : P) = 0 := by
  by_contra h
  exact y.property (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))

/-- The canonical coordinate substitution associated to a family in the maximal ideal of a
finite-variable power series ring over a field. -/
@[stacks 07NM "substitution by a family in the maximal ideal"]
noncomputable def regularParameterSubst (y : Fin n → maximalIdeal P) : P →ₐ[K] P :=
  MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
      constantCoeff_eq_zero_of_mem_maximalIdeal (y i))

/-- The regular-parameter substitution sends each coordinate variable to the corresponding
chosen parameter. -/
@[simp]
theorem regularParameterSubst_X (y : Fin n → maximalIdeal P) (i : Fin n) :
    regularParameterSubst y (X i) = y i := by
  apply substAlgHom_X

/-- Lemma 15.39.2 (1) (Stacks `07NM`): substitution by a regular system of parameters of
`MvPowerSeries (Fin n) K` is bijective. -/
@[stacks 07NM "part 1"]
theorem regularParameterSubst_bijective (y : Fin n → maximalIdeal P)
    (hy : IsRegularSystemOfParameters y) : Function.Bijective (regularParameterSubst y) := sorry

/-- Lemma 15.39.2 (2) (Stacks `07NM`): if `z` is part of a regular system of parameters of
`MvPowerSeries (Fin n) K`, then the quotient by its parameter ideal is a power series ring in
`n - r` variables, with a complementary parameter family giving the coordinates. -/
@[stacks 07NM "part 2"]
theorem exists_quotientAlgEquiv_of_isPartOfRegularSystemOfParameters
    {r : ℕ} (z : Fin r → maximalIdeal P)
    (hz : IsPartOfRegularSystemOfParameters n z) :
    ∃ y : Fin (n - r) → maximalIdeal P,
      ∃ e : (P ⧸ parameterIdeal z) ≃ₐ[K] MvPowerSeries (Fin (n - r)) K,
        ∀ i, e (Ideal.Quotient.mk (parameterIdeal z) (y i : P)) = X i := by
  obtain ⟨h, w, hw, hregular⟩ := hz
  let e := AlgEquiv.ofBijective (regularParameterSubst w)
    (regularParameterSubst_bijective w hregular)
  exact exists_quotientAlgEquiv_of_coordinates h w e
    (regularParameterSubst_X w) z hw

end Field

section CohenRing

variable {Λ : Type u} [CommRing Λ] [IsCohenRing Λ] {n : ℕ}

local notation "P" => MvPowerSeries (Fin n) Λ

/-- The image in `MvPowerSeries (Fin n) Λ` of the residue characteristic of a Cohen ring lies in
the maximal ideal. -/
theorem cohenResidueCharacteristic_mem_maximalIdeal :
    algebraMap Λ P (ringChar (ResidueField Λ)) ∈ maximalIdeal P := by
  have hp : (ringChar (ResidueField Λ) : Λ) ∈ maximalIdeal Λ := by
    rw [IsCohenRing.maximalIdeal_eq_span_residueChar]
    exact Ideal.subset_span (Set.mem_singleton _)
  intro h
  apply hp
  simpa using isUnit_constantCoeff _ h

/-- The residue characteristic, regarded as an element of the maximal ideal of a power series
ring over a Cohen ring. -/
@[stacks 07NM "residue characteristic as a power-series parameter"]
def cohenResidueCharacteristicParameter : maximalIdeal P :=
  ⟨algebraMap Λ P (ringChar (ResidueField Λ)),
    cohenResidueCharacteristic_mem_maximalIdeal⟩

/-- Local instance justification (defeq pin): use the maximal-ideal-adic topology throughout the
Cohen-ring power series evaluation construction. -/
local instance cohenAdicTopology : TopologicalSpace Λ := Ideal.adicTopology (maximalIdeal Λ)

/-- Local instance justification (defeq pin): use the right uniformity associated to the chosen
maximal-ideal-adic additive topology. -/
local instance cohenAdicUniformSpace : UniformSpace Λ :=
  IsTopologicalAddGroup.rightUniformSpace Λ

/-- Local instance justification (proof-local temporary data): record additive compatibility of
the selected adic uniformity only within this construction. -/
local instance cohenAdicIsUniformAddGroup : IsUniformAddGroup Λ :=
  isUniformAddGroup_of_addCommGroup

/-- Local instance justification (proof-local temporary data): record the ring-topology law for
the selected adic topology only within this construction. -/
local instance cohenAdicIsTopologicalRing : IsTopologicalRing Λ := by
  letI : NonarchimedeanRing Λ := (maximalIdeal Λ).nonarchimedean
  infer_instance

/-- Local instance justification (defeq pin): take the maximal ideal as the distinguished ideal
for the selected adic topology. -/
local instance cohenAdicWithIdeal : WithIdeal Λ := ⟨maximalIdeal Λ⟩

/-- Local instance justification (proof-local temporary data): expose completeness for the
selected adic uniformity only while constructing evaluation. -/
local instance cohenAdicCompleteSpace : CompleteSpace Λ :=
  ((show IsAdic (maximalIdeal Λ) from rfl).isAdicComplete_iff.mp inferInstance).1

/-- Local instance justification (proof-local temporary data): expose separation for the selected
adic topology only while constructing evaluation. -/
local instance cohenAdicT2Space : T2Space Λ :=
  ((show IsAdic (maximalIdeal Λ) from rfl).isAdicComplete_iff.mp inferInstance).2

/-- A finite family in the maximal ideal of a power series ring over a Cohen ring admits
convergent power series evaluation. -/
theorem hasEval_of_mem_maximalIdeal {σ : Type*} [Finite σ]
    (y : σ → maximalIdeal P) : HasEval (fun i ↦ (y i : P)) := by
  refine ⟨fun i ↦ ?_, by simp⟩
  apply LinearTopology.isTopologicallyNilpotent_of_constantCoeff
  apply WithIdeal.isTopologicallyNilpotent_of_mem
  intro h
  exact (y i).property (isUnit_iff_constantCoeff.mpr h)

/-- The canonical continuous evaluation map associated to a finite family in the maximal ideal
of a power series ring over a Cohen ring. -/
@[stacks 07NM "continuous evaluation at Cohen-ring parameters"]
noncomputable def cohenParameterEval (y : Fin n → maximalIdeal P) :
    MvPowerSeries (Fin n) Λ →ₐ[Λ] P :=
  MvPowerSeries.aeval (hasEval_of_mem_maximalIdeal y)

/-- The Cohen-ring parameter evaluation sends each coordinate variable to the corresponding
chosen parameter. -/
@[simp]
theorem cohenParameterEval_X (y : Fin n → maximalIdeal P) (i : Fin n) :
    cohenParameterEval y (X i) = y i := by
  rw [cohenParameterEval, coe_aeval, eval₂_X]

/-- Lemma 15.39.2 (3) (Stacks `07NM`): if the residue characteristic followed by `y` is a
regular system of parameters, then continuous evaluation at `y` is bijective. -/
@[stacks 07NM "part 3"]
theorem cohenParameterEval_bijective (y : Fin n → maximalIdeal P)
    (hy : IsRegularSystemOfParameters (Fin.cons cohenResidueCharacteristicParameter y)) :
    Function.Bijective (cohenParameterEval y) := sorry

/-- Lemma 15.39.2 (4), inequality clause (Stacks `07NM`): if the residue characteristic followed
by an `r`-term family is part of a regular system of parameters of length `n + 1`, then `r ≤ n`. -/
@[stacks 07NM "part 4 length"]
theorem cohenPartialParameters_length_le {r : ℕ} (z : Fin r → maximalIdeal P)
    (hz : IsPartOfRegularSystemOfParameters (n + 1)
      (Fin.cons cohenResidueCharacteristicParameter z)) :
    r ≤ n := by
  exact Nat.le_of_succ_le_succ hz.choose

/-- Lemma 15.39.2 (4) (Stacks `07NM`): if the residue characteristic followed by `z` is part of
a regular system of parameters, then quotienting by the parameter ideal of `z` leaves a power
series ring in `n - r` variables over the same Cohen ring. -/
@[stacks 07NM "part 4"]
theorem exists_cohenQuotientAlgEquiv_of_isPartOfRegularSystemOfParameters
    {r : ℕ} (z : Fin r → maximalIdeal P)
    (hz : IsPartOfRegularSystemOfParameters (n + 1)
      (Fin.cons cohenResidueCharacteristicParameter z)) :
    ∃ y : Fin (n - r) → maximalIdeal P,
      ∃ e : (P ⧸ parameterIdeal z) ≃ₐ[Λ] MvPowerSeries (Fin (n - r)) Λ,
        ∀ i, e (Ideal.Quotient.mk (parameterIdeal z) (y i : P)) = X i := by
  obtain ⟨h, w, hw, hregular⟩ := hz
  have hle : r ≤ n := Nat.le_of_succ_le_succ h
  let v : Fin n → maximalIdeal (MvPowerSeries (Fin n) Λ) := fun i ↦ w i.succ
  have hw0 : w 0 = cohenResidueCharacteristicParameter := by
    simpa using hw 0
  have hwcons : Fin.cons cohenResidueCharacteristicParameter v = w := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hw0.symm
    · simp [v]
  have hv : IsRegularSystemOfParameters
      (Fin.cons cohenResidueCharacteristicParameter v) := hwcons.symm ▸ hregular
  let e := AlgEquiv.ofBijective (cohenParameterEval v)
    (cohenParameterEval_bijective v hv)
  apply exists_quotientAlgEquiv_of_coordinates hle v e (cohenParameterEval_X v) z
  intro i
  change w ((Fin.castLE hle i).succ) = z i
  have hi : (Fin.castLE hle i).succ = Fin.castLE h i.succ := rfl
  rw [hi]
  simpa only [Fin.cons_succ] using hw i.succ

end CohenRing

end MvPowerSeries
