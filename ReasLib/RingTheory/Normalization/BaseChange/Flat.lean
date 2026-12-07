module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Localization.TotalQuotient.Algebra
public import ReasLib.RingTheory.Normalization.Basic
public import ReasLib.RingTheory.Localization.AtPrime.TotalQuotient
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

@[expose] public section

/-!
# Flat base change of normalization

This leaf owns the canonical maps from a normalization and its tensor base change into the total
quotient ring of a flat algebra.  It does not assume that the target algebra is henselian or
complete; those specializations live in the neighboring `Henselian` and `Completion` leaves.
-/

universe u v w

open scoped TensorProduct nonZeroDivisors

namespace Normalization.BaseChange

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The normalization of `R` maps canonically to the total quotient ring of a flat `R`-algebra
`S`. -/
noncomputable def toTotalQuotient :
    Normalization.normalizationRing R →ₐ[R] Localization.totalQuotientRing S :=
  (IsScalarTower.toAlgHom R (integralClosure R (Localization.totalQuotientRing S))
      (Localization.totalQuotientRing S)).comp
    ((Localization.totalQuotientAlgMap :
        Localization.totalQuotientRing R →ₐ[R] Localization.totalQuotientRing S).mapIntegralClosure)

/-- Compute the flat normalization map on an element of the source normalization. -/
theorem toTotalQuotient_apply (x : Normalization.normalizationRing R) :
    toTotalQuotient x =
      (IsScalarTower.toAlgHom R (integralClosure R (Localization.totalQuotientRing S))
        (Localization.totalQuotientRing S))
        (((Localization.totalQuotientAlgMap :
          Localization.totalQuotientRing R →ₐ[R] Localization.totalQuotientRing S).mapIntegralClosure) x) := rfl

/-- The canonical tensor/base-change map from `normalizationRing R ⊗[R] S` to the total quotient
ring of `S`. -/
noncomputable def tensorToTotalQuotient :
    Normalization.normalizationRing R ⊗[R] S →ₐ[R] Localization.totalQuotientRing S :=
  Algebra.TensorProduct.productMap
    (toTotalQuotient :
      Normalization.normalizationRing R →ₐ[R] Localization.totalQuotientRing S)
    (IsScalarTower.toAlgHom R S (Localization.totalQuotientRing S))

/-- Compute the tensor normalization map on a pure tensor. -/
theorem tensorToTotalQuotient_tmul
    (x : Normalization.normalizationRing R) (s : S) :
    tensorToTotalQuotient (TensorProduct.tmul R x s) =
      toTotalQuotient x * algebraMap S (Localization.totalQuotientRing S) s := rfl

/-- The flat normalization map lands in the target normalization: integrality over `R`
remains integrality over `S`. -/
noncomputable def toNormalization :
    Normalization.normalizationRing R →ₐ[R] Normalization.normalizationRing S :=
  (toTotalQuotient : Normalization.normalizationRing R →ₐ[R]
    Localization.totalQuotientRing S).codRestrict
      ((integralClosure S (Localization.totalQuotientRing S)).restrictScalars R)
      (fun x ↦ ((Algebra.IsIntegral.isIntegral (R := R) x).map
        (toTotalQuotient (R := R) (S := S))).tower_top)

/-- Forgetting integrality recovers the total-quotient-ring map. -/
@[simp] theorem toNormalization_coe (x : Normalization.normalizationRing R) :
    ((toNormalization (S := S) x : Normalization.normalizationRing S) : Localization.totalQuotientRing S) =
      (toTotalQuotient x : Localization.totalQuotientRing S) := rfl

/-- The tensor base-change map with its codomain restricted to the normalization. -/
noncomputable def tensorToNormalization :
    Normalization.normalizationRing R ⊗[R] S →ₐ[R] Normalization.normalizationRing S :=
  Algebra.TensorProduct.productMap
    (toNormalization : Normalization.normalizationRing R →ₐ[R]
      Normalization.normalizationRing S)
    (IsScalarTower.toAlgHom R S (Normalization.normalizationRing S))

/-- The normalization base-change map on pure tensors. -/
@[simp] theorem tensorToNormalization_tmul
    (x : Normalization.normalizationRing R) (s : S) :
    tensorToNormalization (TensorProduct.tmul R x s) =
      toNormalization x * algebraMap S (Normalization.normalizationRing S) s := rfl

/-- Normalization commutes with localization for a reduced ring with finitely many
minimal primes. The algebra map is the canonical flat normalization map above. -/
theorem normalization_isLocalization [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    letI : Algebra (Normalization.normalizationRing R) (Normalization.normalizationRing S) :=
      (toNormalization (R := R) (S := S)).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (Normalization.normalizationRing R) M)
      (Normalization.normalizationRing S) := by
  letI : Algebra (Localization.totalQuotientRing R) (Localization.totalQuotientRing S) :=
    (Localization.totalQuotientAlgMap (R := R) (S := S)).toRingHom.toAlgebra
  letI : IsScalarTower R (Localization.totalQuotientRing R)
      (Localization.totalQuotientRing S) :=
    .of_algebraMap_eq fun r ↦ (Localization.totalQuotientAlgMap_apply r).symm
  letI : Algebra (Normalization.normalizationRing R) (Normalization.normalizationRing S) :=
    (toNormalization (R := R) (S := S)).toRingHom.toAlgebra
  letI : IsScalarTower R (Normalization.normalizationRing R)
      (Normalization.normalizationRing S) :=
    .of_algebraMap_eq fun r ↦ (toNormalization (R := R) (S := S)).commutes r |>.symm
  letI : IsScalarTower (Normalization.normalizationRing R) (Normalization.normalizationRing S)
      (Localization.totalQuotientRing S) := .of_algebraMap_eq fun _ ↦ rfl
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (Localization.totalQuotientRing R) M)
      (Localization.totalQuotientRing S) := Localization.totalQuotient_isLocalization M S hfinite
  exact IsLocalization.integralClosure M

/-- The canonical tensor map is bijective for a localization of a reduced ring with
finitely many minimal primes. This is the localization case, not arbitrary flat base change. -/
theorem tensorToNormalization_bijective [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    Function.Bijective (tensorToNormalization (R := R) (S := S)) := by
  letI : Algebra (Normalization.normalizationRing R) (Normalization.normalizationRing S) :=
    (toNormalization (R := R) (S := S)).toRingHom.toAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid (Normalization.normalizationRing R) M)
      (Normalization.normalizationRing S) := normalization_isLocalization M hfinite
  let e := IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (Normalization.normalizationRing R) M)
    (Normalization.normalizationRing R ⊗[R] S) (Normalization.normalizationRing S)
  have he : e.toRingHom = (tensorToNormalization (R := R) (S := S)).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (Normalization.normalizationRing R) M)
    apply RingHom.ext
    intro x
    change e (algebraMap _ _ x) = tensorToNormalization (x ⊗ₜ[R] 1)
    rw [e.commutes, tensorToNormalization_tmul, map_one, mul_one]
    rfl
  have hfun := congrArg (fun f : (Normalization.normalizationRing R ⊗[R] S) →+*
    Normalization.normalizationRing S ↦ (f : _ → _)) he
  exact hfun ▸ e.bijective

/-- The actual normalization base-change equivalence for a localization. Its forward
map is the previously defined canonical tensor map. -/
noncomputable def tensorNormalizationEquiv [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    letI : Algebra S (Normalization.normalizationRing R ⊗[R] S) :=
      Algebra.TensorProduct.rightAlgebra
    Normalization.normalizationRing R ⊗[R] S ≃ₐ[S] Normalization.normalizationRing S := by
  letI : Algebra S (Normalization.normalizationRing R ⊗[R] S) :=
    Algebra.TensorProduct.rightAlgebra
  let e := RingEquiv.ofBijective (tensorToNormalization (R := R) (S := S)).toRingHom
    (tensorToNormalization_bijective M hfinite)
  refine { e with commutes' := ?_ }
  intro s
  change tensorToNormalization ((1 : Normalization.normalizationRing R) ⊗ₜ[R] s) = _
  rw [tensorToNormalization_tmul, map_one, one_mul]

/-- Computation of the localization equivalence on a pure tensor. -/
@[simp] theorem tensorNormalizationEquiv_tmul [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite)
    (x : Normalization.normalizationRing R) (s : S) :
    tensorNormalizationEquiv M hfinite (x ⊗ₜ[R] s) =
      toNormalization x * algebraMap S (Normalization.normalizationRing S) s := rfl

end

section ClosedFiber

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- After localization, tensoring the normalization with any further algebra agrees with
base changing the original normalization. -/
noncomputable def normalizationTensorResidueEquiv
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Module.Flat R S] [IsReduced R]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    K ⊗[S] normalizationRing S ≃ₐ[K] K ⊗[R] normalizationRing R := by
  letI : Algebra S (normalizationRing R ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  let a := tensorNormalizationEquiv (S := S) M hfinite
  let b : S ⊗[R] normalizationRing R ≃ₐ[S] normalizationRing S :=
    { toRingEquiv := (Algebra.TensorProduct.comm R S (normalizationRing R)).toRingEquiv.trans
        a.toRingEquiv
      commutes' := fun s ↦ by
        change a ((1 : normalizationRing R) ⊗ₜ[R] s) = _
        rw [tensorNormalizationEquiv_tmul, map_one, one_mul] }
  exact (Algebra.TensorProduct.congr ((AlgEquiv.refl : K ≃ₐ[K] K)) b.symm).trans
    (Algebra.TensorProduct.cancelBaseChange R S K K (normalizationRing R))

set_option maxHeartbeats 2000000 in
/-- The inverse base-change equivalence on pure tensors uses the canonical normalization map. -/
theorem normalizationTensorResidueEquiv_symm_tmul
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Module.Flat R S] [IsReduced R]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite)
    (k : K) (n : normalizationRing R) :
    (normalizationTensorResidueEquiv (R := R) (S := S) (K := K) M hfinite).symm (k ⊗ₜ[R] n) =
      k ⊗ₜ[S] toNormalization n := by
  simp [normalizationTensorResidueEquiv, tensorNormalizationEquiv_tmul]

/-- Identify the residue field of the maximal prime with the local-ring residue field. -/
noncomputable def localPrimeResidueEquiv (S : Type v) [CommRing S] [IsLocalRing S] :
    (IsLocalRing.maximalIdeal S).ResidueField ≃ₐ[S] IsLocalRing.ResidueField S := by
  let e : IsLocalRing.ResidueField S ≃+* (IsLocalRing.maximalIdeal S).ResidueField :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal
    (IsLocalRing.maximalIdeal S) (Localization.AtPrime (IsLocalRing.maximalIdeal S))
  refine { e.symm with commutes' := ?_ }
  intro s
  apply e.injective
  change e (e.symm (algebraMap S (IsLocalRing.maximalIdeal S).ResidueField s)) =
    e (algebraMap S (IsLocalRing.ResidueField S) s)
  rw [e.apply_symm_apply]
  rfl

/-- The closed normalization fiber as an algebra over the local-ring residue field.
This explicit structure is local to the constructions that use it. -/
@[reducible]
noncomputable def localNormalizationFiberAlgebra (S : Type v)
    [CommRing S] [IsLocalRing S] :
    Algebra (IsLocalRing.ResidueField S)
      ((IsLocalRing.maximalIdeal S).Fiber (normalizationRing S)) :=
  ((algebraMap (IsLocalRing.maximalIdeal S).ResidueField
    ((IsLocalRing.maximalIdeal S).Fiber (normalizationRing S))).comp
      (localPrimeResidueEquiv S).symm.toRingHom).toAlgebra

/-- The closed normalization fiber after localization is the residue-field base change
of the original normalization. -/
noncomputable def localizationNormalizationFiberEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Flat R S] [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    letI := localNormalizationFiberAlgebra S
    (IsLocalRing.maximalIdeal S).Fiber (normalizationRing S) ≃ₐ[IsLocalRing.ResidueField S]
      (IsLocalRing.ResidueField S ⊗[R] normalizationRing R) := by
  letI := localNormalizationFiberAlgebra S
  let e := (Algebra.TensorProduct.congr (localPrimeResidueEquiv S)
    ((AlgEquiv.refl : normalizationRing S ≃ₐ[S] normalizationRing S))).toRingEquiv.trans
      (normalizationTensorResidueEquiv (R := R) (S := S) (K := IsLocalRing.ResidueField S) M hfinite).toRingEquiv
  refine { e with commutes' := ?_ }
  intro k
  change normalizationTensorResidueEquiv (R := R) (S := S) (K := IsLocalRing.ResidueField S) M hfinite
    ((localPrimeResidueEquiv S) ((localPrimeResidueEquiv S).symm k) ⊗ₜ[S]
      (1 : normalizationRing S)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (normalizationTensorResidueEquiv (R := R) (S := S) (K := IsLocalRing.ResidueField S) M hfinite).commutes k


set_option maxHeartbeats 2000000 in
/-- Compute the inverse closed-fiber equivalence on a pure tensor. -/
theorem localizationNormalizationFiberEquiv_symm_tmul
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Flat R S] [IsReduced R]
    (M : Submonoid R) [IsLocalization M S] (hfinite : (minimalPrimes R).Finite) :
    letI := localNormalizationFiberAlgebra S
    ∀ (k : IsLocalRing.ResidueField S) (n : normalizationRing R),
      (localizationNormalizationFiberEquiv (R := R) (S := S) M hfinite).symm (k ⊗ₜ[R] n) =
        (localPrimeResidueEquiv S).symm k ⊗ₜ[S] toNormalization n := by
  letI := localNormalizationFiberAlgebra S
  intro k n
  change (Algebra.TensorProduct.congr (localPrimeResidueEquiv S)
    (AlgEquiv.refl : normalizationRing S ≃ₐ[S] normalizationRing S)).symm
    ((normalizationTensorResidueEquiv (R := R) (S := S) (K := IsLocalRing.ResidueField S) M hfinite).symm (k ⊗ₜ[R] n)) = _
  rw [normalizationTensorResidueEquiv_symm_tmul]
  rfl

/-- Transport the closed normalization fiber along an equivalence of local rings,
using the canonical localization comparison. -/
noncomputable def normalizationFiberEquivOfRingEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsReduced R] (e : R ≃+* S) (hfinite : (minimalPrimes R).Finite) :
    (IsLocalRing.maximalIdeal R).Fiber (normalizationRing R) ≃+*
      (IsLocalRing.maximalIdeal S).Fiber (normalizationRing S) := by
  letI : Algebra R S := e.toRingHom.toAlgebra
  letI := localNormalizationFiberAlgebra S
  letI : IsLocalization (⊥ : Submonoid R) S :=
    IsLocalization.of_le_isUnit_of_bijective (by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := hz
      have hr' : r = 1 := Submonoid.mem_bot.mp hr
      subst r
      simpa only [map_one] using (IsUnit.submonoid S).one_mem) e.bijective
  letI : Module.Flat R S := IsLocalization.flat S (⊥ : Submonoid R)
  let eA : R ≃ₐ[R] S := { e with commutes' := fun _ ↦ rfl }
  let eResidue := IsLocalRing.ResidueField.mapAlgEquiv eA
  let eLeft := (localPrimeResidueEquiv R).trans eResidue
  exact (Algebra.TensorProduct.congr eLeft
    ((AlgEquiv.refl : normalizationRing R ≃ₐ[R] normalizationRing R))).toRingEquiv.trans
      (localizationNormalizationFiberEquiv (S := S) (⊥ : Submonoid R) hfinite).toRingEquiv.symm


/-- The transported normalization fiber respects the induced map on residue fields. -/
theorem normalizationFiberEquivOfRingEquiv_residue
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsReduced R] (e : R ≃+* S) (hfinite : (minimalPrimes R).Finite) :
    letI := localNormalizationFiberAlgebra R
    letI := localNormalizationFiberAlgebra S
    ∀ k : IsLocalRing.ResidueField R,
      normalizationFiberEquivOfRingEquiv e hfinite (algebraMap _ _ k) =
        algebraMap _ _ (IsLocalRing.ResidueField.mapEquiv e k) := by
  letI := localNormalizationFiberAlgebra R
  letI := localNormalizationFiberAlgebra S
  letI : Algebra R S := e.toRingHom.toAlgebra
  letI := localNormalizationFiberAlgebra S
  letI : IsLocalization (⊥ : Submonoid R) S :=
    IsLocalization.of_le_isUnit_of_bijective (by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := hz
      have hr' : r = 1 := Submonoid.mem_bot.mp hr
      subst r
      simpa only [map_one] using (IsUnit.submonoid S).one_mem) e.bijective
  letI : Module.Flat R S := IsLocalization.flat S (⊥ : Submonoid R)
  let eA : R ≃ₐ[R] S := { e with commutes' := fun _ ↦ rfl }
  let eResidue := IsLocalRing.ResidueField.mapAlgEquiv eA
  let eLeft := (localPrimeResidueEquiv R).trans eResidue
  let eF := localizationNormalizationFiberEquiv (S := S) (⊥ : Submonoid R) hfinite
  intro k
  have he : (Algebra.TensorProduct.congr eLeft
      (AlgEquiv.refl : normalizationRing R ≃ₐ[R] normalizationRing R))
      (algebraMap (IsLocalRing.ResidueField R)
        ((IsLocalRing.maximalIdeal R).Fiber (normalizationRing R)) k) =
        algebraMap (IsLocalRing.ResidueField S)
          (IsLocalRing.ResidueField S ⊗[R] normalizationRing R)
          (IsLocalRing.ResidueField.mapEquiv e k) := by
    change eResidue ((localPrimeResidueEquiv R) ((localPrimeResidueEquiv R).symm k)) ⊗ₜ[R]
        (1 : normalizationRing R) = (IsLocalRing.ResidueField.mapEquiv e k) ⊗ₜ[R] 1
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change eF.symm ((Algebra.TensorProduct.congr eLeft
    (AlgEquiv.refl : normalizationRing R ≃ₐ[R] normalizationRing R))
      (algebraMap _ _ k)) = _
  rw [he]
  exact eF.symm.commutes _

end ClosedFiber

end Normalization.BaseChange
