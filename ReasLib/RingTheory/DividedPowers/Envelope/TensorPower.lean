module

public import ReasLib.RingTheory.MvPolynomial.TensorPower
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.DividedPowers.Envelope.Universal

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace DividedPowerEnvelope.TensorPower

variable {A : Type u} [CommRing A] {ι : Type u}
variable {I : Ideal A} {γ : DividedPowers I} {JP : Ideal (MvPolynomial ι A)}
variable {hIJP : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ JP}
variable (EP : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) JP hIJP)

/-- Embed polynomial coefficients into divided-power polynomials over the envelope. -/
def coefficientMap (n : ℕ) : MvPolynomial ι A →+* DPPolynomial EP.D (ι × Fin n) :=
  (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n))).comp EP.toD

/-- The divided-power polynomial ring with its explicitly induced base-algebra structure. -/
def polynomialAlgebra (n : ℕ) : CommAlgCat A :=
  @CommAlgCat.of A _ (DPPolynomial EP.D (ι × Fin n)) _
    (((coefficientMap EP n).comp (algebraMap A (MvPolynomial ι A))).toAlgebra)

/-- The zeroth slot embeds coefficients; a positive slot subtracts its indexed variable. -/
def slotMap (n : ℕ) (j : Fin (n + 1)) : MvPolynomial ι A →ₐ[A] polynomialAlgebra EP n :=
  Fin.cases
    { toRingHom := coefficientMap EP n, commutes' := fun _ ↦ rfl }
    (fun k ↦ MvPolynomial.aeval (fun i ↦
      coefficientMap EP n (MvPolynomial.X i) - DPPolynomial.X EP.D (i, k))) j

/-- Evaluate the canonical finite tensor product in the divided-power polynomial ring. -/
def tensorMap (n : ℕ) : MvPolynomial.TensorPower.carrier A ι n →+* DPPolynomial EP.D (ι × Fin n) :=
  (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)).toRingHom

/-- Evaluation on the zeroth slot is the coefficient embedding. -/
theorem tensorMap_coprojection (n : ℕ) :
    (tensorMap EP n).comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom =
      coefficientMap EP n := by
  apply RingHom.ext
  intro f
  change MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
    (MvPolynomial.TensorPower.slot A ι n 0 f) = _
  rw [MvPolynomial.TensorPower.liftSlots_slot]
  rfl

/-- Evaluation takes each zeroth-minus-positive coordinate difference to its variable. -/
theorem tensorMap_difference (n : ℕ) (i : ι) (j : Fin n) :
    tensorMap EP n (MvPolynomial.TensorPower.difference A ι i j) =
      DPPolynomial.X EP.D (i, j) := by
  change MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
    (MvPolynomial.TensorPower.slot A ι n 0 (MvPolynomial.X i) -
      MvPolynomial.TensorPower.slot A ι n j.succ (MvPolynomial.X i)) = _
  rw [map_sub, MvPolynomial.TensorPower.liftSlots_slot, MvPolynomial.TensorPower.liftSlots_slot]
  simp only [slotMap, Fin.cases_zero, Fin.cases_succ, MvPolynomial.aeval_X]
  exact sub_sub_cancel _ _

/-- Tensor evaluation respects the divided powers of the base ideal. -/
theorem tensorMap_isDPMorphism (n : ℕ) :
    DividedPowers.IsDPMorphism γ (DPPolynomial.dividedPowers EP.D.dividedPowers)
      ((tensorMap EP n).comp (algebraMap A (MvPolynomial.TensorPower.carrier A ι n))) := by
  have hcomp :
      (tensorMap EP n).comp (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) =
      (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n))).comp EP.base.toRingHom := by
    rw [EP.base_toD]
    ext a
    exact (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)).commutes a
  rw [hcomp]
  exact (DPPolynomial.dividedPowers_algebraMap_isDPMorphism EP.D.dividedPowers).comp _
    EP.base.isDPMorphism

variable {C : Type u} [CommRing C] [Algebra A C]
variable (π : MvPolynomial ι A →ₐ[A] C) (hJP : JP = RingHom.ker π.toRingHom)
variable (n : ℕ) {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
variable (hJn : Jn = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
variable (En : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)

include π hJP hJn in
/-- Tensor evaluation takes the presentation kernel into the extended divided-power ideal. -/
theorem tensorMap_map_ideal :
    Ideal.map (tensorMap EP n) Jn ≤ DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal := by
  classical
  letI : Algebra A (DPPolynomial EP.D (ι × Fin n)) := (polynomialAlgebra EP n).algebra
  have heval {R : Type u} [CommRing R] [Algebra A R]
      (fs : Fin (n + 1) → MvPolynomial ι A →ₐ[A] R)
      (j : Fin (n + 1)) (f : MvPolynomial ι A) :
      MvPolynomial.TensorPower.liftSlots A ι n fs
        (MvPolynomial.TensorPower.slot A ι n j f) = fs j f := by
    simp [MvPolynomial.TensorPower.liftSlots, MvPolynomial.TensorPower.slot,
      MvPolynomial.TensorPower.liftMap, PiTensorProduct.liftAlgHom,
      PiTensorProduct.singleAlgHom, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hne
      simp [Pi.mulSingle, hne]
    · simp
  let K : Ideal (DPPolynomial EP.D (ι × Fin n)) :=
    DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal
  let q := Ideal.Quotient.mkₐ A K
  let c := slotMap EP n 0
  let t := MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
  let δ := MvPolynomial.TensorPower.liftSlots A ι n
    (fun _ ↦ AlgHom.id A (MvPolynomial ι A))
  have hX (i : ι) (j : Fin n) : q (DPPolynomial.X EP.D (i, j)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show DPPolynomial.positiveIdeal EP.D (ι × Fin n) ≤ K from le_sup_right)
    change DividedPowerAlgebra.dp EP.D 1 (Finsupp.single (i, j) 1) ∈
      DPPolynomial.positiveIdeal EP.D (ι × Fin n)
    exact Ideal.subset_span ⟨((i, j), ⟨1, Nat.zero_lt_one⟩), rfl⟩
  have hslots (j : Fin (n + 1)) : q.comp (slotMap EP n j) = q.comp c := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rfl
    · apply MvPolynomial.algHom_ext
      intro i
      change q (MvPolynomial.aeval (fun i ↦
        coefficientMap EP n (MvPolynomial.X i) - DPPolynomial.X EP.D (i, k))
          (MvPolynomial.X i)) = q (coefficientMap EP n (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, map_sub, hX, sub_zero]
  have hfactor : q.comp t = (q.comp c).comp δ := by
    apply PiTensorProduct.algHom_ext
    intro j
    apply AlgHom.ext
    intro f
    change q (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
        (MvPolynomial.TensorPower.slot A ι n j f)) =
      q (c (MvPolynomial.TensorPower.liftSlots A ι n
        (fun _ ↦ AlgHom.id A (MvPolynomial ι A))
          (MvPolynomial.TensorPower.slot A ι n j f)))
    rw [heval, heval]
    exact DFunLike.congr_fun (hslots j) f
  have hdiag : MvPolynomial.TensorPower.diagonal A ι π n = π.comp δ := by
    apply PiTensorProduct.algHom_ext
    intro j
    apply AlgHom.ext
    intro f
    change MvPolynomial.TensorPower.liftSlots A ι n (fun _ ↦ π)
        (MvPolynomial.TensorPower.slot A ι n j f) =
      π (MvPolynomial.TensorPower.liftSlots A ι n
        (fun _ ↦ AlgHom.id A (MvPolynomial ι A))
          (MvPolynomial.TensorPower.slot A ι n j f))
    rw [heval, heval]
    rfl
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hδ : δ x ∈ JP := by
    rw [hJP, RingHom.mem_ker]
    exact (DFunLike.congr_fun hdiag x).symm.trans
      (show x ∈ RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom from
        hJn ▸ hx)
  have hc : coefficientMap EP n (δ x) ∈ K :=
    (show Ideal.map (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n))) EP.D.ideal ≤ K
      from le_sup_left) (Ideal.mem_map_of_mem _ (EP.ideal_map (Ideal.mem_map_of_mem _ hδ)))
  change tensorMap EP n x ∈ K
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (q.comp t) x = 0
  rw [hfactor]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hc

variable (hEn : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) hIJn En)

/-- The tensor-envelope comparison obtained from its universal divided-power factorization. -/
def toPolynomialDP : En.D ⟶ DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
    (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal) (DPPolynomial.dividedPowers EP.D.dividedPowers) :=
  (@hEn (DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
    (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal) (DPPolynomial.dividedPowers EP.D.dividedPowers))
    (tensorMap EP n) (tensorMap_isDPMorphism EP n)
    (tensorMap_map_ideal EP π hJP n hJn)).choose

/-- The underlying ring map of the canonical tensor-envelope factorization. -/
def toPolynomial : En.D →+* DPPolynomial EP.D (ι × Fin n) :=
  (toPolynomialDP EP π hJP n hJn En hEn).toRingHom

/-- The envelope comparison factors the specified tensor evaluation map. -/
theorem toPolynomial_comp_toD :
    (toPolynomial EP π hJP n hJn En hEn).comp En.toD = tensorMap EP n := by
  exact (@hEn (DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
    (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal) (DPPolynomial.dividedPowers EP.D.dividedPowers))
    (tensorMap EP n) (tensorMap_isDPMorphism EP n)
    (tensorMap_map_ideal EP π hJP n hJn)).choose_spec.1

/-- The envelope comparison is the unique compatible divided-power factorization. -/
theorem toPolynomial_unique
    (f : En.D ⟶ DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
      (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal) (DPPolynomial.dividedPowers EP.D.dividedPowers))
    (hf : f.toRingHom.comp En.toD = tensorMap EP n) :
    f = toPolynomialDP EP π hJP n hJn En hEn := by
  exact (@hEn (DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
    (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal) (DPPolynomial.dividedPowers EP.D.dividedPowers))
    (tensorMap EP n) (tensorMap_isDPMorphism EP n)
    (tensorMap_map_ideal EP π hJP n hJn)).choose_spec.2 f hf

/-- The zeroth-slot presentation map respects the base divided powers. -/
theorem baseToTensor_isDPMorphism :
    DividedPowers.IsDPMorphism γ En.D.dividedPowers
      ((En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom).comp
        (algebraMap A (MvPolynomial ι A))) := by
  have hcomp :
      (En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom).comp
        (algebraMap A (MvPolynomial ι A)) = En.base.toRingHom := by
    rw [En.base_toD]
    ext a
    exact congrArg En.toD ((MvPolynomial.TensorPower.slot A ι n 0).commutes a)
  rw [hcomp]
  exact En.base.isDPMorphism

include π hJP hJn in
/-- The zeroth-slot presentation map sends the base presentation kernel into the tensor ideal. -/
theorem baseToTensor_map_ideal :
    Ideal.map (En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom) JP ≤ En.D.ideal := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  apply En.ideal_map
  apply Ideal.mem_map_of_mem
  rw [hJn, RingHom.mem_ker]
  have heval : MvPolynomial.TensorPower.diagonal A ι π n
      (MvPolynomial.TensorPower.slot A ι n 0 x) = π x := by
    classical
    simp [MvPolynomial.TensorPower.diagonal, MvPolynomial.TensorPower.liftSlots,
      MvPolynomial.TensorPower.slot, MvPolynomial.TensorPower.liftMap,
      PiTensorProduct.liftAlgHom, PiTensorProduct.singleAlgHom,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
    rw [Finset.prod_eq_single 0]
    · simp
    · intro j _ hne
      simp [Pi.mulSingle, hne]
    · simp
  exact heval.trans (show π x = 0 from (show x ∈ RingHom.ker π.toRingHom from hJP ▸ hx))

variable (hEP : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJP EP)

/-- The divided-power map of envelopes induced by the zeroth tensor slot. -/
def baseToTensorDP : EP.D ⟶ En.D :=
  (@hEP En.D (En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom)
    (baseToTensor_isDPMorphism n En) (baseToTensor_map_ideal π hJP n hJn En)).choose

/-- The underlying ring map of the zeroth-slot map of divided-power envelopes. -/
def baseToTensor : EP.D →+* En.D := (baseToTensorDP EP π hJP n hJn En hEP).toRingHom

/-- The base-envelope map factors the zeroth-slot presentation map. -/
theorem baseToTensor_spec :
    (baseToTensor EP π hJP n hJn En hEP).comp EP.toD =
      En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom := by
  exact (@hEP En.D (En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom)
    (baseToTensor_isDPMorphism n En) (baseToTensor_map_ideal π hJP n hJn En)).choose_spec.1

/-- The base-envelope map is unique among compatible divided-power factorizations. -/
theorem baseToTensor_unique (f : EP.D ⟶ En.D)
    (hf : f.toRingHom.comp EP.toD = En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom) :
    f = baseToTensorDP EP π hJP n hJn En hEP := by
  exact (@hEP En.D (En.toD.comp (MvPolynomial.TensorPower.slot A ι n 0).toRingHom)
    (baseToTensor_isDPMorphism n En) (baseToTensor_map_ideal π hJP n hJn En)).choose_spec.2 f hf

/-- The tensor-envelope comparison sends the base-envelope map to coefficient inclusion. -/
theorem toPolynomial_comp_baseToTensor :
    (toPolynomial EP π hJP n hJn En hEn).comp (baseToTensor EP π hJP n hJn En hEP) =
      algebraMap EP.D (DPPolynomial EP.D (ι × Fin n)) := by
  let b := DPPolynomial.algebraMapDP (ι := ι × Fin n) EP.D.dividedPowers
  let g := (toPolynomialDP EP π hJP n hJn En hEn).comp
    (baseToTensorDP EP π hJP n hJn En hEP)
  have hg : g.toRingHom.comp EP.toD = b.toRingHom.comp EP.toD := by
    change (toPolynomial EP π hJP n hJn En hEn).comp
      ((baseToTensor EP π hJP n hJn En hEP).comp EP.toD) = coefficientMap EP n
    rw [baseToTensor_spec, ← RingHom.comp_assoc, toPolynomial_comp_toD]
    exact tensorMap_coprojection EP n
  have hbase : DividedPowers.IsDPMorphism γ
      (DPPolynomial.dividedPowers EP.D.dividedPowers)
      ((b.toRingHom.comp EP.toD).comp (algebraMap A (MvPolynomial ι A))) := by
    rw [RingHom.comp_assoc, ← EP.base_toD]
    exact (b.comp EP.base).isDPMorphism
  have hideal : Ideal.map (b.toRingHom.comp EP.toD) JP ≤
      DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono EP.ideal_map).trans b.ideal_comp
  have huniq := @hEP (DividedPowerRing.of (DPPolynomial EP.D (ι × Fin n))
    (DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal)
    (DPPolynomial.dividedPowers EP.D.dividedPowers)) (b.toRingHom.comp EP.toD) hbase hideal
  have heq : g = b := huniq.unique hg rfl
  exact congrArg DividedPowers.DPMorphism.toRingHom heq

include π hJn in
/-- A coordinate difference lies in the tensor envelope's divided-power ideal. -/
theorem difference_mem_ideal (i : ι) (j : Fin n) :
    En.toD (MvPolynomial.TensorPower.difference A ι i j) ∈ En.D.ideal := by
  apply En.ideal_map
  apply Ideal.mem_map_of_mem
  rw [hJn, RingHom.mem_ker]
  simp [MvPolynomial.TensorPower.difference, MvPolynomial.TensorPower.diagonal_slot]

/-- Evaluate coefficients through the zeroth-slot envelope map and each divided-power
variable at the corresponding zeroth-minus-positive coordinate difference. -/
def fromPolynomial : DPPolynomial EP.D (ι × Fin n) →+* En.D :=
  DPPolynomial.lift (baseToTensorDP EP π hJP n hJn En hEP)
    (fun ij ↦ ⟨En.toD (MvPolynomial.TensorPower.difference A ι ij.1 ij.2),
      difference_mem_ideal π n hJn En ij.1 ij.2⟩)

/-- The explicit coordinate evaluation reverses tensor-envelope evaluation. -/
theorem fromPolynomial_toPolynomial (x : En.D) :
    fromPolynomial EP π hJP n hJn En hEP (toPolynomial EP π hJP n hJn En hEn x) = x := by
  classical
  letI : Algebra A (DPPolynomial EP.D (ι × Fin n)) := (polynomialAlgebra EP n).algebra
  let xs : (ι × Fin n) → En.D.ideal := fun ij ↦
    ⟨En.toD (MvPolynomial.TensorPower.difference A ι ij.1 ij.2),
      difference_mem_ideal π n hJn En ij.1 ij.2⟩
  let ψ := DPPolynomial.dpLift (baseToTensorDP EP π hJP n hJn En hEP) xs
  have hc (f : MvPolynomial ι A) :
      fromPolynomial EP π hJP n hJn En hEP (coefficientMap EP n f) =
        En.toD (MvPolynomial.TensorPower.slot A ι n 0 f) := by
    have h := RingHom.congr_fun
      (DPPolynomial.lift_comp_algebraMap (baseToTensorDP EP π hJP n hJn En hEP) xs)
      (EP.toD f)
    exact h.trans (RingHom.congr_fun (baseToTensor_spec EP π hJP n hJn En hEP) f)
  have hslots (j : Fin (n + 1)) :
      ((fromPolynomial EP π hJP n hJn En hEP).comp (tensorMap EP n)).comp
          (MvPolynomial.TensorPower.slot A ι n j).toRingHom =
        En.toD.comp (MvPolynomial.TensorPower.slot A ι n j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change fromPolynomial EP π hJP n hJn En hEP
        (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
          (MvPolynomial.TensorPower.slot A ι n j (MvPolynomial.C a))) = _
      rw [MvPolynomial.TensorPower.liftSlots_slot]
      have hj : slotMap EP n j (MvPolynomial.C a) = coefficientMap EP n (MvPolynomial.C a) :=
        (slotMap EP n j).commutes a
      rw [hj, hc]
      exact congrArg En.toD (((MvPolynomial.TensorPower.slot A ι n 0).commutes a).trans
        ((MvPolynomial.TensorPower.slot A ι n j).commutes a).symm)
    · intro i
      change fromPolynomial EP π hJP n hJn En hEP
        (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)
          (MvPolynomial.TensorPower.slot A ι n j (MvPolynomial.X i))) = _
      rw [MvPolynomial.TensorPower.liftSlots_slot]
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact hc (MvPolynomial.X i)
      · change fromPolynomial EP π hJP n hJn En hEP
          (MvPolynomial.aeval (fun i ↦ coefficientMap EP n (MvPolynomial.X i) -
            DPPolynomial.X EP.D (i, k)) (MvPolynomial.X i)) = _
        rw [MvPolynomial.aeval_X, map_sub, hc]
        change En.toD (MvPolynomial.TensorPower.slot A ι n 0 (MvPolynomial.X i)) -
          DPPolynomial.lift (baseToTensorDP EP π hJP n hJn En hEP) xs
            (DPPolynomial.X EP.D (i, k)) = _
        rw [DPPolynomial.lift_X]
        change En.toD (MvPolynomial.TensorPower.slot A ι n 0 (MvPolynomial.X i)) -
          En.toD (MvPolynomial.TensorPower.slot A ι n 0 (MvPolynomial.X i) -
            MvPolynomial.TensorPower.slot A ι n k.succ (MvPolynomial.X i)) = _
        rw [map_sub, sub_sub_cancel]
        rfl
  have hfactor : (fromPolynomial EP π hJP n hJn En hEP).comp (tensorMap EP n) = En.toD := by
    let f := (fromPolynomial EP π hJP n hJn En hEP).comp (tensorMap EP n)
    have hpure : f.toMonoidHom.comp (PiTensorProduct.tprodMonoidHom A) =
        En.toD.toMonoidHom.comp (PiTensorProduct.tprodMonoidHom A) := by
      apply MonoidHom.pi_ext
      intro j p
      exact RingHom.congr_fun (hslots j) p
    have hscalar (a : A) : f (algebraMap A _ a) = En.toD (algebraMap A _ a) := by
      have h := RingHom.congr_fun (hslots 0) (algebraMap A (MvPolynomial ι A) a)
      change f (MvPolynomial.TensorPower.slot A ι n 0 (algebraMap A (MvPolynomial ι A) a)) =
        En.toD (MvPolynomial.TensorPower.slot A ι n 0 (algebraMap A (MvPolynomial ι A) a)) at h
      rw [AlgHom.commutes] at h
      exact h
    apply RingHom.ext
    intro y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a p =>
        change f (a • PiTensorProduct.tprod A p) = En.toD (a • PiTensorProduct.tprod A p)
        rw [Algebra.smul_def, map_mul, map_mul, hscalar]
        exact congrArg (fun z ↦ En.toD (algebraMap A _ a) * z) (DFunLike.congr_fun hpure p)
    | add y z hy hz =>
        change f (y + z) = En.toD (y + z)
        rw [map_add, map_add, hy, hz]
  have hcomp : (ψ.comp (toPolynomialDP EP π hJP n hJn En hEn)).toRingHom.comp En.toD =
      (DividedPowers.DPMorphism.id En.D.dividedPowers).toRingHom.comp En.toD := by
    change (fromPolynomial EP π hJP n hJn En hEP).comp
      ((toPolynomial EP π hJP n hJn En hEn).comp En.toD) = En.toD
    rw [toPolynomial_comp_toD]
    exact hfactor
  have hbase : DividedPowers.IsDPMorphism γ En.D.dividedPowers
      (En.toD.comp (algebraMap A (MvPolynomial.TensorPower.carrier A ι n))) := by
    rw [← En.base_toD]
    exact En.base.isDPMorphism
  have huniq := @hEn En.D En.toD hbase En.ideal_map
  have heq : ψ.comp (toPolynomialDP EP π hJP n hJn En hEn) =
      DividedPowers.DPMorphism.id En.D.dividedPowers := huniq.unique hcomp rfl
  exact DFunLike.congr_fun heq x

/-- Tensor-envelope evaluation reverses the explicit coordinate evaluation. -/
theorem toPolynomial_fromPolynomial (x : DPPolynomial EP.D (ι × Fin n)) :
    toPolynomial EP π hJP n hJn En hEn (fromPolynomial EP π hJP n hJn En hEP x) = x := by
  let xs : (ι × Fin n) → En.D.ideal := fun ij ↦
    ⟨En.toD (MvPolynomial.TensorPower.difference A ι ij.1 ij.2),
      difference_mem_ideal π n hJn En ij.1 ij.2⟩
  let ψ := DPPolynomial.dpLift (baseToTensorDP EP π hJP n hJn En hEP) xs
  let b := DPPolynomial.algebraMapDP (ι := ι × Fin n) EP.D.dividedPowers
  let ys : (ι × Fin n) → DPPolynomial.ideal EP.D (ι × Fin n) EP.D.ideal :=
    fun ij ↦ ⟨DPPolynomial.X EP.D ij, DPPolynomial.X_mem_ideal _ _ _ ij⟩
  have hcomp : (toPolynomialDP EP π hJP n hJn En hEn).comp ψ =
      DPPolynomial.dpLift b ys := by
    apply DPPolynomial.dpLift_unique
    · change (toPolynomial EP π hJP n hJn En hEn).comp
        ((fromPolynomial EP π hJP n hJn En hEP).comp
          (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n)))) = _
      rw [show (fromPolynomial EP π hJP n hJn En hEP).comp
          (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n))) =
          (baseToTensorDP EP π hJP n hJn En hEP).toRingHom from
        DPPolynomial.lift_comp_algebraMap _ _]
      exact toPolynomial_comp_baseToTensor EP π hJP n hJn En hEn hEP
    · intro ij
      change toPolynomial EP π hJP n hJn En hEn
        (DPPolynomial.lift (baseToTensorDP EP π hJP n hJn En hEP) xs (DPPolynomial.X EP.D ij)) = _
      rw [DPPolynomial.lift_X]
      have ht := RingHom.congr_fun (toPolynomial_comp_toD EP π hJP n hJn En hEn)
        (MvPolynomial.TensorPower.difference A ι ij.1 ij.2)
      change toPolynomial EP π hJP n hJn En hEn
        (En.toD (MvPolynomial.TensorPower.difference A ι ij.1 ij.2)) = _ at ht
      exact ht.trans (tensorMap_difference EP n ij.1 ij.2)
  have hid : DividedPowers.DPMorphism.id
      (DPPolynomial.dividedPowers (ι := ι × Fin n) EP.D.dividedPowers) =
      DPPolynomial.dpLift b ys := by
    apply DPPolynomial.dpLift_unique
    · rfl
    · intro ij
      rfl
  exact DFunLike.congr_fun (hcomp.trans hid.symm) x

include hEP in
/-- Universal tensor envelopes are identified by the concrete divided-power polynomial map. -/
theorem toPolynomial_bijective :
    Function.Bijective (toPolynomial EP π hJP n hJn En hEn) :=
  ⟨Function.LeftInverse.injective (fromPolynomial_toPolynomial EP π hJP n hJn En hEn hEP),
    Function.RightInverse.surjective (toPolynomial_fromPolynomial EP π hJP n hJn En hEn hEP)⟩

end DividedPowerEnvelope.TensorPower
