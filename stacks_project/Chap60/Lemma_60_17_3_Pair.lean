module

public import ReasLib.RingTheory.DividedPowers.Envelope.Coordinates
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.QuasiNilpotent
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import stacks_project.Chap60.«60_17_0_1»
public import stacks_project.Chap60.«60_17_0_2»
public import stacks_project.Chap60.«60_17_0_3»
public import stacks_project.Chap60.Remark_60_6_8_Connection

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

universe u

noncomputable section

section Presentation

variable {A : Type u} [CommRing A] (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)
variable (J : Ideal (MvPolynomial ι A))
variable (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J)
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial ι A)) hIJ E)

/-- The canonical ring map from `A` into the completed envelope `D`. -/
noncomputable def crystallineDBaseMap :
    A →+* crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE :=
  (algebraMap E.D (crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE)).comp
    (E.toD.comp (algebraMap A (MvPolynomial ι A)))

/-- The `A`-algebra structure on the completed envelope `D`. -/
noncomputable instance crystallineD.algebra :
    Algebra A (crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE) :=
  (crystallineDBaseMap p I γ π hπ J hJ hIC hpnil hIJ E hE).toAlgebra

/-- Unfolding of the base map into the completed envelope. -/
theorem crystallineDBaseMap_comp :
    crystallineDBaseMap p I γ π hπ J hJ hIC hpnil hIJ E hE =
      (algebraMap E.D (crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE)).comp
        (E.toD.comp (algebraMap A (MvPolynomial ι A))) :=
  rfl

/-- The `p`-adic ideal of the completed envelope `D`. -/
noncomputable def crystallineD.pIdeal :
    Ideal (crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE) :=
  Ideal.span {(p : crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE)}

/-- Unfolding of the `p`-adic ideal of `D`. -/
theorem crystallineD.pIdeal_eq :
    crystallineD.pIdeal p I γ π hπ J hJ hIC hpnil hIJ E hE =
      Ideal.span {(p : crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE)} :=
  rfl

/-- The image of a polynomial coordinate `x_i` in the completed envelope `D`. -/
noncomputable def crystallineD.X (i : ι) :
    crystallineD p I γ π hπ J hJ hIC hpnil hIJ E hE :=
  AdicCompletion.of (Ideal.span {(p : E.D)}) E.D (E.toD (MvPolynomial.X i))

/-- Unfolding of the image of `x_i` in `D`. -/
theorem crystallineD.X_eq (i : ι) :
    crystallineD.X p I γ π hπ J hJ hIC hpnil hIJ E hE i =
      AdicCompletion.of (Ideal.span {(p : E.D)}) E.D (E.toD (MvPolynomial.X i)) :=
  rfl

end Presentation

open DividedPowerEnvelope.Coordinates
open scoped TensorProduct

variable {A ι : Type u} [CommRing A] {I : Ideal A} {γ : DividedPowers I}
variable {J : Ideal (MvPolynomial ι A)}
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (p : ℕ)
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)

/-- Coordinate differentials in the completion of the original envelope forms.
This model is canonically compared with forms on the completed envelope by
`DividedPowerEnvelope.Coordinates.completedFormsEquiv`. -/
abbrev crystallineOmegaD.dX := DividedPowerEnvelope.Coordinates.dX E p

/-- Completed coordinates, with no finite-index hypothesis. -/
abbrev crystallineOmegaD.completedBasis :=
  AdicCompletion.congr (AdicCompletion.principalIdeal E.D p) (basis E hE).repr

/-- The actual continuous coordinate functional. -/
abbrev crystallineOmegaD.coord :=
  DividedPowerEnvelope.Coordinates.completedCoord E hE p

/-- Completed coordinate reconstruction replaces algebraic finite spanning. -/
theorem crystallineOmegaD.dX_span (ω : completedForms E p) :
    (crystallineOmegaD.completedBasis p E hE).symm
      (crystallineOmegaD.completedBasis p E hE ω) = ω :=
  (crystallineOmegaD.completedBasis p E hE).symm_apply_apply ω

/-- The relative connection type uses the structural map of this explicit envelope. -/
abbrev CrystallineConnectionPair.connectionType (M : Type u) [AddCommGroup M]
    [Module (completedRing E p) M] :=
  -- The envelope selects the relative coefficient algebra, locally.
  letI := baseAlgebra E
  Connection.Adic A E.D E.D.dividedPowers p M

/-- Complete coefficients with an actual completed connection and its two
additional properties. The Leibniz proof is part of `Connection.Adic`. -/
structure CrystallineConnectionPair (M : Type u) [AddCommGroup M]
    [Module (completedRing E p) M] where
  isAdicComplete : IsAdicComplete (AdicCompletion.principalIdeal (completedRing E p) p) M
  connection : CrystallineConnectionPair.connectionType p E M
  isIntegrable :
    letI := baseAlgebra E
    Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p connection
  isTopologicallyQuasiNilpotent :
    letI := baseAlgebra E
    Connection.Adic.IsTopologicallyQuasiNilpotent connection isAdicComplete
      (crystallineOmegaD.coord p E hE)

namespace CrystallineConnectionPair

variable {M N Q : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
variable [Module (completedRing E p) M] [Module (completedRing E p) N]
variable [Module (completedRing E p) Q]

/-- Completed tensors with the original-envelope differential model. -/
abbrev completedTensor (M : Type u) [AddCommGroup M] [Module (completedRing E p) M] :=
  AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
    (M ⊗[completedRing E p] completedForms E p)

/-- The canonical completion map on tensors. -/
abbrev completedTensor.of (M : Type u) [AddCommGroup M] [Module (completedRing E p) M] :=
  (AdicCompletion.of (AdicCompletion.principalIdeal (completedRing E p) p)
    (M ⊗[completedRing E p] completedForms E p)).toAddMonoidHom

/-- Tensor functoriality in the coefficients. -/
abbrev completedTensor.map (f : M →ₗ[completedRing E p] N) :=
  (AdicCompletion.map (AdicCompletion.principalIdeal (completedRing E p) p)
    (TensorProduct.map f (LinearMap.id : completedForms E p →ₗ[completedRing E p] _))).toAddMonoidHom

/-- The additive map of the supplied actual connection. -/
abbrev nabla (P : CrystallineConnectionPair p E hE M) :=
  letI := baseAlgebra E
  P.connection.toAddMonoidHom

/-- The Leibniz law retained by an actual connection. -/
theorem spec_leibniz (P : CrystallineConnectionPair p E hE M)
    (b : completedRing E p) (m : M) :
    letI := baseAlgebra E
    (nabla p E hE P) (b • m) = b • (nabla p E hE P) m +
      AdicCompletion.of (AdicCompletion.principalIdeal (completedRing E p) p) _ (m ⊗ₜ[completedRing E p]
        DPPolynomial.DeRham.completedDerivation A E.D E.D.dividedPowers p b) :=
  letI := baseAlgebra E
  P.connection.leibniz b m

/-- Construct a pair from an actual connection and separately supplied properties.
In particular no arbitrary additive map is declared to be a connection. -/
def of (M : Type u) [AddCommGroup M] [Module (completedRing E p) M]
    (conn : connectionType p E M)
    (hComplete : IsAdicComplete (AdicCompletion.principalIdeal (completedRing E p) p) M)
    (hLeibniz : letI := baseAlgebra E
      ∀ (b : completedRing E p) (m : M),
        conn.toAddMonoidHom (b • m) = b • conn.toAddMonoidHom m +
          AdicCompletion.of (AdicCompletion.principalIdeal (completedRing E p) p) _ (m ⊗ₜ[completedRing E p]
            DPPolynomial.DeRham.completedDerivation A E.D E.D.dividedPowers p b))
    (hIntegrable : letI := baseAlgebra E
      Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p conn)
    (hQuasiNilpotent : letI := baseAlgebra E
      Connection.Adic.IsTopologicallyQuasiNilpotent conn hComplete
        (crystallineOmegaD.coord p E hE)) : CrystallineConnectionPair p E hE M :=
  letI := baseAlgebra E
  { isAdicComplete := hComplete
    connection := { toAddMonoidHom := conn.toAddMonoidHom, leibniz := hLeibniz }
    isIntegrable := hIntegrable
    isTopologicallyQuasiNilpotent := hQuasiNilpotent }

/-- The constructor retains the actual connection map. -/
theorem of_nabla (P : CrystallineConnectionPair p E hE M) :
    (nabla p E hE (of p E hE M P.connection P.isAdicComplete (spec_leibniz p E hE P)
      P.isIntegrable P.isTopologicallyQuasiNilpotent)) = (nabla p E hE P) := rfl

/-- The coordinate operator is actual completed contraction, followed by completeness. -/
def connectionPartial (P : CrystallineConnectionPair p E hE M) (i : ι) : M →+ M :=
  letI := baseAlgebra E
  Connection.Adic.«partial» P.connection P.isAdicComplete (crystallineOmegaD.coord p E hE i)

/-- At each level a completed form is represented by an algebraic form.
The power submodule is taken over the completed coefficient ring. -/
theorem completedForms_stage_representative (ω : completedForms E p) (n : ℕ) :
    ∃ x : forms E, ω - AdicCompletion.of (AdicCompletion.principalIdeal E.D p) _ x ∈
      AdicCompletion.principalIdeal (completedRing E p) p ^ n •
        (⊤ : Submodule (completedRing E p) (completedForms E p)) := by
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective
    (AdicCompletion.principalIdeal E.D p ^ n • (⊤ : Submodule E.D (forms E)))
    (AdicCompletion.eval (AdicCompletion.principalIdeal E.D p) _ n ω)
  refine ⟨x, ?_⟩
  have hmem : ω - AdicCompletion.of (AdicCompletion.principalIdeal E.D p) _ x ∈
      AdicCompletion.principalIdeal E.D p ^ n •
        (⊤ : Submodule E.D (completedForms E p)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton (p : E.D))]
    change AdicCompletion.eval (AdicCompletion.principalIdeal E.D p) _ n _ = 0
    rw [map_sub, AdicCompletion.eval_of, ← hx, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem ⊢
  obtain ⟨y, _, hy⟩ := hmem
  refine ⟨y, Submodule.mem_top, ?_⟩
  simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hy

/-- The completed coordinate functionals have the expected values on variable
forms. This calculation uses the algebraic basis before completion. -/
theorem coord_dX (i j : ι) :
    letI := Classical.decEq ι
    crystallineOmegaD.coord p E hE i (crystallineOmegaD.dX p E j) =
      if i = j then 1 else 0 := by
  classical
  have hcoord : crystallineOmegaD.coord p E hE i =
      AdicCompletion.map (AdicCompletion.principalIdeal E.D p) ((basis E hE).coord i) := by
    first
    | rfl
    | exact AdicCompletion.map_comp (AdicCompletion.principalIdeal E.D p)
        (basis E hE).repr.toLinearMap (Finsupp.lapply i)
  rw [hcoord, crystallineOmegaD.dX, DividedPowerEnvelope.Coordinates.dX,
    ← basis_apply E hE j, AdicCompletion.map_of]
  by_cases h : i = j
  · subst j
    simp
    rfl
  · simp [Module.Basis.coord_apply, h]

/-- A finite vector of coefficients synthesizes a tensor of coordinate forms. -/
def coordinateTensor : (ι →₀ M) →ₗ[completedRing E p]
    M ⊗[completedRing E p] completedForms E p :=
  Finsupp.lsum (completedRing E p) fun i ↦
    (TensorProduct.mk (completedRing E p) M (completedForms E p)).flip
      (crystallineOmegaD.dX p E i)

/-- The completed variable form is the image of its algebraic basis vector. -/
theorem dX_eq_of_basis (i : ι) :
    crystallineOmegaD.dX p E i =
      AdicCompletion.of (AdicCompletion.principalIdeal E.D p) _ (basis E hE i) :=
  congrArg (AdicCompletion.of (AdicCompletion.principalIdeal E.D p) (forms E))
    (basis_apply E hE i).symm

include hE in
/-- Every tensor is a finite sum of coordinate tensors modulo any fixed
power of `p`, even when there are infinitely many polynomial variables. -/
theorem coordinateTensor_stage_surjective (n : ℕ) :
    Function.Surjective
      ((AdicCompletion.principalIdeal (completedRing E p) p ^ n •
        (⊤ : Submodule (completedRing E p)
          (M ⊗[completedRing E p] completedForms E p))).mkQ.comp
            (coordinateTensor (M := M) p E)) := by
  classical
  let R := completedRing E p
  let W := completedForms E p
  let K := AdicCompletion.principalIdeal R p ^ n •
    (⊤ : Submodule R (M ⊗[R] W))
  let f := K.mkQ.comp (coordinateTensor (M := M) p E)
  intro z
  obtain ⟨t, rfl⟩ := K.mkQ_surjective z
  change K.mkQ t ∈ LinearMap.range f
  induction t using TensorProduct.induction_on with
  | zero => simpa using (LinearMap.range f).zero_mem
  | add t u ht hu => simpa only [map_add] using (LinearMap.range f).add_mem ht hu
  | tmul m ω =>
    obtain ⟨x, hx⟩ := completedForms_stage_representative p E ω n
    have hmap : Submodule.map (TensorProduct.mk R M W m)
        (AdicCompletion.principalIdeal R p ^ n • ⊤) ≤ K := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have heq : K.mkQ (m ⊗ₜ[R] ω) =
        K.mkQ (m ⊗ₜ[R] AdicCompletion.of (AdicCompletion.principalIdeal E.D p) _ x) := by
      apply (Submodule.Quotient.eq K).mpr
      simpa only [TensorProduct.mk_apply, TensorProduct.tmul_sub] using hmap ⟨_, hx, rfl⟩
    rw [heq, ← (basis E hE).linearCombination_repr x]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      TensorProduct.tmul_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    rw [← IsScalarTower.algebraMap_smul R ((basis E hE).repr x i),
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    refine ⟨Finsupp.single i
      ((algebraMap E.D R ((basis E hE).repr x i)) • m), ?_⟩
    change K.mkQ (coordinateTensor p E
      (Finsupp.single i ((algebraMap E.D R ((basis E hE).repr x i)) • m))) = _
    rw [coordinateTensor, Finsupp.lsum_single]
    change K.mkQ (_ ⊗ₜ[R] crystallineOmegaD.dX p E i) = _
    exact congrArg
      (fun ω : completedForms E p ↦ K.mkQ
        (((algebraMap E.D R ((basis E hE).repr x i)) • m) ⊗ₜ[R] ω))
      (dX_eq_of_basis p E hE i)

/-- Contraction recovers the coefficient of a finite coordinate tensor. -/
theorem contraction_coordinateTensor (v : ι →₀ M) (i : ι) :
    letI := baseAlgebra E
    Connection.Adic.contraction (M := M) (crystallineOmegaD.coord p E hE i)
      (coordinateTensor p E v) = v i := by
  classical
  letI := baseAlgebra E
  have h : (Connection.Adic.contraction (M := M) (crystallineOmegaD.coord p E hE i)).comp
      (coordinateTensor p E) = Finsupp.lapply i := by
    apply Finsupp.lhom_ext
    intro j m
    change (Connection.Adic.contraction (M := M) (crystallineOmegaD.coord p E hE i))
      (coordinateTensor p E (Finsupp.single j m)) = (Finsupp.single j m) i
    erw [coordinateTensor, Finsupp.lsum_single]
    change crystallineOmegaD.coord p E hE i (crystallineOmegaD.dX p E j) • m =
      (Finsupp.single j m) i
    rw [coord_dX]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  exact LinearMap.congr_fun h v

set_option maxHeartbeats 800000 in
/-- Finite coefficients at a fixed level are the reductions of the actual
completed contractions, rather than arbitrary expansion coefficients. -/
theorem connectionPartial_stage_coefficients (P : CrystallineConnectionPair p E hE M)
    (m : M) (n : ℕ) :
    ∃ v : ι →₀ M,
      (AdicCompletion.principalIdeal (completedRing E p) p ^ n •
        (⊤ : Submodule (completedRing E p)
          (M ⊗[completedRing E p] completedForms E p))).mkQ (coordinateTensor p E v) =
        AdicCompletion.eval (AdicCompletion.principalIdeal (completedRing E p) p)
          (M ⊗[completedRing E p] completedForms E p) n (nabla p E hE P m) ∧
      ∀ i, (AdicCompletion.principalIdeal (completedRing E p) p ^ n •
        (⊤ : Submodule (completedRing E p) M)).mkQ (connectionPartial p E hE P i m) =
        (AdicCompletion.principalIdeal (completedRing E p) p ^ n •
          (⊤ : Submodule (completedRing E p) M)).mkQ (v i) := by
  classical
  letI := baseAlgebra E
  let R := completedRing E p
  obtain ⟨v, hv⟩ := coordinateTensor_stage_surjective (M := M) p E hE n
    (AdicCompletion.eval (AdicCompletion.principalIdeal R p) _ n (nabla p E hE P m))
  refine ⟨v, hv, ?_⟩
  have hcoeff (i : ι) :
      (AdicCompletion.principalIdeal R p ^ n • (⊤ : Submodule R M)).mkQ
          (connectionPartial p E hE P i m) =
        (AdicCompletion.principalIdeal R p ^ n • (⊤ : Submodule R M)).mkQ (v i) := by
    have hpartial := congrArg (AdicCompletion.eval (AdicCompletion.principalIdeal R p) M n)
      (Connection.Adic.partial_apply P.connection P.isAdicComplete
        (crystallineOmegaD.coord p E hE i) m)
    rw [AdicCompletion.eval_of] at hpartial
    change _ = (Connection.Adic.contraction (M := M) (crystallineOmegaD.coord p E hE i)).reduceModIdeal
      (AdicCompletion.principalIdeal R p ^ n)
      (AdicCompletion.eval (AdicCompletion.principalIdeal R p) _ n (nabla p E hE P m)) at hpartial
    erw [← hv] at hpartial
    change _ = Submodule.Quotient.mk
      (Connection.Adic.contraction (M := M) (crystallineOmegaD.coord p E hE i)
        (coordinateTensor p E v)) at hpartial
    rw [contraction_coordinateTensor] at hpartial
    exact hpartial
  exact hcoeff

set_option maxHeartbeats 800000 in
/-- Each finite adic level of the connection is reconstructed by finitely many
coordinate operators; the finite support may depend on the element and level. -/
theorem connectionPartial_spec (P : CrystallineConnectionPair p E hE M)
    (m : M) (n : ℕ) :
    ∃ s : Finset ι,
      AdicCompletion.eval (AdicCompletion.principalIdeal (completedRing E p) p)
        (M ⊗[completedRing E p] completedForms E p) n ((nabla p E hE P) m) =
      ∑ i ∈ s, AdicCompletion.eval (AdicCompletion.principalIdeal (completedRing E p) p)
        (M ⊗[completedRing E p] completedForms E p) n
        (completedTensor.of p E M
          (connectionPartial p E hE P i m ⊗ₜ[completedRing E p] crystallineOmegaD.dX p E i)) := by
  classical
  let R := completedRing E p
  let W := completedForms E p
  let K := AdicCompletion.principalIdeal R p ^ n • (⊤ : Submodule R (M ⊗[R] W))
  obtain ⟨v, hv, hcoeff⟩ := connectionPartial_stage_coefficients p E hE P m n
  refine ⟨v.support, ?_⟩
  erw [← hv]
  change K.mkQ (coordinateTensor p E v) = _
  simp only [coordinateTensor, Finsupp.lsum_apply, Finsupp.sum, map_sum,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg
    (((TensorProduct.mk R M W).flip (crystallineOmegaD.dX p E i)).reduceModIdeal
      (AdicCompletion.principalIdeal R p ^ n)) (hcoeff i).symm

/-- The first coordinate derivatives have finite support at every adic level. -/
theorem connectionPartial_finiteSupport (P : CrystallineConnectionPair p E hE M)
    (m : M) (n : ℕ) :
    Set.Finite {i : ι | connectionPartial p E hE P i m ∉
      AdicCompletion.principalIdeal (completedRing E p) p ^ n •
        (⊤ : Submodule (completedRing E p) M)} := by
  classical
  obtain ⟨v, _, hv⟩ := connectionPartial_stage_coefficients p E hE P m n
  apply v.support.finite_toSet.subset
  intro i hi
  apply Finsupp.mem_support_iff.mpr
  intro hzero
  apply hi
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (AdicCompletion.principalIdeal (completedRing E p) p ^ n •
    (⊤ : Submodule (completedRing E p) M)).mkQ _ = 0
  exact (hv i).trans (by rw [hzero, map_zero])

/-- Additive coordinate operators preserve the submodule of multiples of `p`. -/
theorem connectionPartial_mem_p_smul (P : CrystallineConnectionPair p E hE M)
    (i : ι) {m : M}
    (hm : m ∈ AdicCompletion.principalIdeal (completedRing E p) p •
      (⊤ : Submodule (completedRing E p) M)) :
    connectionPartial p E hE P i m ∈
      AdicCompletion.principalIdeal (completedRing E p) p •
        (⊤ : Submodule (completedRing E p) M) := by
  rw [Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hm ⊢
  obtain ⟨x, _, rfl⟩ := hm
  refine ⟨connectionPartial p E hE P i x, Submodule.mem_top, ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using
    (map_nsmul (connectionPartial p E hE P i) p x).symm

/-- Stacks 07JE: coordinate indices and positive iteration counts are jointly
finite modulo `p`. The zeroth iterate is excluded since it equals `m` for every
index, even when the polynomial presentation has infinitely many variables. -/
theorem isTopologicallyQuasiNilpotent_positiveIterates
    (P : CrystallineConnectionPair p E hE M) (m : M) :
    Set.Finite {ik : ι × ℕ | 0 < ik.2 ∧
      (connectionPartial p E hE P ik.1)^[ik.2] m ∉
        AdicCompletion.principalIdeal (completedRing E p) p •
          (⊤ : Submodule (completedRing E p) M)} := by
  let S := AdicCompletion.principalIdeal (completedRing E p) p •
    (⊤ : Submodule (completedRing E p) M)
  let θ := fun i ↦ connectionPartial p E hE P i
  have hsupport : Set.Finite {i : ι | θ i m ∉ S} := by
    simpa only [pow_one] using connectionPartial_finiteSupport p E hE P m 1
  have hqn : ∀ i, Set.Finite {k : ℕ | (θ i)^[k] m ∉ S} :=
    letI := baseAlgebra E
    P.isTopologicallyQuasiNilpotent m
  have hfinite := hsupport.biUnion
    (fun i _ ↦ (hqn i).image (fun k ↦ (i, k)))
  apply hfinite.subset
  rintro ⟨i, k⟩ ⟨hk, hkm⟩
  have hi : θ i m ∉ S := by
    intro him
    have hmem : ∀ n : ℕ, (θ i)^[n + 1] m ∈ S := by
      intro n
      induction n with
      | zero => exact him
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact connectionPartial_mem_p_smul p E hE P i ih
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact hkm (hmem n)
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,
    Set.mem_image_of_mem (fun k ↦ (i, k)) hkm⟩⟩

/-- Completeness is supplied by the pair. -/
theorem spec_complete (P : CrystallineConnectionPair p E hE M) :
    IsAdicComplete (AdicCompletion.principalIdeal (completedRing E p) p) M := P.isAdicComplete

/-- Intrinsic integrability is supplied by the pair. -/
theorem spec_integrable (P : CrystallineConnectionPair p E hE M) :
    letI := baseAlgebra E
    Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p P.connection :=
  letI := baseAlgebra E
  P.isIntegrable

/-- Coordinatewise quasi-nilpotence is retained by the supplied pair. -/
theorem isTopologicallyQuasiNilpotent_apply
    (P : CrystallineConnectionPair p E hE M) (m : M) (i : ι) :
    Set.Finite {k : ℕ | (connectionPartial p E hE P i)^[k] m ∉
      (AdicCompletion.principalIdeal (completedRing E p) p •
        (⊤ : Submodule (completedRing E p) M))} :=
  letI := baseAlgebra E
  P.isTopologicallyQuasiNilpotent m i

/-- The three additional properties are supplied, while Leibniz is retained
by the actual connection itself. -/
theorem spec (P : CrystallineConnectionPair p E hE M) :
    letI := baseAlgebra E
    IsAdicComplete (AdicCompletion.principalIdeal (completedRing E p) p) M ∧
      Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p P.connection ∧
      Connection.Adic.IsTopologicallyQuasiNilpotent P.connection P.isAdicComplete
        (crystallineOmegaD.coord p E hE) :=
  letI := baseAlgebra E
  ⟨P.isAdicComplete, P.isIntegrable, P.isTopologicallyQuasiNilpotent⟩

/-- Horizontal morphisms are owned by the general completed-connection interface. -/
abbrev Hom (P : CrystallineConnectionPair p E hE M) (Q : CrystallineConnectionPair p E hE N) :=
  letI := baseAlgebra E
  Connection.Adic.Hom P.connection Q.connection

/-- Horizontal morphisms require their actual commutation proof. -/
def Hom.of {P : CrystallineConnectionPair p E hE M} {Q : CrystallineConnectionPair p E hE N}
    (f : M →ₗ[completedRing E p] N)
    (hf : ∀ m, (nabla p E hE Q) (f m) = completedTensor.map p E f ((nabla p E hE P) m)) : Hom p E hE P Q :=
  letI := baseAlgebra E
  Connection.Adic.Hom.of f hf

/-- The identity is the horizontal identity of the actual connection. -/
def Hom.id (P : CrystallineConnectionPair p E hE M) : Hom p E hE P P :=
  letI := baseAlgebra E
  Connection.Adic.Hom.id P.connection

/-- Composition uses the supplied horizontal maps. -/
def Hom.comp {X : CrystallineConnectionPair p E hE M}
    {Y : CrystallineConnectionPair p E hE N} {Z : CrystallineConnectionPair p E hE Q}
    (f : Hom p E hE X Y) (g : Hom p E hE Y Z) : Hom p E hE X Z :=
  letI := baseAlgebra E
  Connection.Adic.Hom.comp (A := A) (δ := E.D.dividedPowers) f g

/-- The horizontal identity retains the identity linear map. -/
theorem Hom.id_toLinearMap (P : CrystallineConnectionPair p E hE M) :
    letI := baseAlgebra E
    (Hom.id p E hE P).toLinearMap = LinearMap.id := rfl

end CrystallineConnectionPair
