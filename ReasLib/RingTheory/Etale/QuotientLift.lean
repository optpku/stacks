module

public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale lifting across a quotient

This leaf constructs an etale lift from a specified finite presentation and lifted
relations, with an explicit reduction equivalence. The existence statement chooses those
inputs only inside its Prop-valued proof; no particular lift is selected by the data API.

@stack 04D1
-/

@[expose] public section

universe u v

open TensorProduct

namespace Algebra.Etale

/-! Explicit coefficient lifts for the construction in Tag 04D1. The model and its
localization depend on the supplied polynomials, rather than on a choice of preimages. -/
namespace QuotientLift

variable {R : Type u} [CommRing R] {ι σ : Type*}

/-- The algebra defined by the supplied lifted relations. -/
abbrev Model (f : σ → MvPolynomial ι R) :=
  MvPolynomial ι R ⧸ Ideal.span (Set.range f)

/-- The lifted Jacobian determinant, for the specified relation-to-variable map. -/
noncomputable def jacobian [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial ι R) (m : σ → ι) : MvPolynomial ι R :=
  Matrix.det (fun i j ↦ MvPolynomial.pderiv (m i) (f j))

/-- Invert the lifted Jacobian in the algebra defined by the lifted relations. -/
abbrev Lift [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial ι R) (m : σ → ι) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (jacobian f m))

section TensorModel

variable (I : Ideal R) {Sbar : Type v} [CommRing Sbar]
  [Algebra (R ⧸ I) Sbar] [Algebra R Sbar] [IsScalarTower R (R ⧸ I) Sbar]
  (P : Algebra.Presentation (R ⧸ I) Sbar ι σ)
  (f : σ → MvPolynomial ι R)
  (hf : ∀ j, MvPolynomial.map (algebraMap R (R ⧸ I)) (f j) = P.relation j)

include hf in
lemma aeval_relation (j : σ) : MvPolynomial.aeval P.val (f j) = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap (R ⧸ I), hf,
    P.aeval_val_relation]

/-- Evaluate the lifted variables in the given reduced algebra. -/
noncomputable def tensorModelHom : (R ⧸ I) ⊗[R] Model f →ₐ[R ⧸ I] Sbar :=
  Algebra.TensorProduct.lift (Algebra.ofId (R ⧸ I) Sbar)
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval P.val) <| by
      simp_rw [← RingHom.mem_ker, ← SetLike.le_def, Ideal.span_le]
      rintro a ⟨j, rfl⟩
      exact aeval_relation I P f hf j)
    fun _ _ ↦ Commute.all _ _

@[simp]
lemma tensorModelHom_tmul (x : R ⧸ I) (y : MvPolynomial ι R) :
    tensorModelHom I P f hf (x ⊗ₜ[R] Ideal.Quotient.mk _ y) =
      algebraMap (R ⧸ I) Sbar x * MvPolynomial.aeval P.val y := rfl

omit [Algebra R Sbar] [IsScalarTower R (R ⧸ I) Sbar] in
include hf in
lemma tensor_relation (j : σ) :
    (MvPolynomial.algebraTensorAlgEquiv R (R ⧸ I)).symm (P.relation j) =
      1 ⊗ₜ[R] f j := by
  rw [← hf j, MvPolynomial.algebraTensorAlgEquiv_symm_map]

/-- The inverse uses the section already supplied by `P`, followed by the tensor and
quotient maps; it does not select a preimage of the reduction comparison. -/
noncomputable def tensorModelInv : Sbar →ₐ[R ⧸ I] (R ⧸ I) ⊗[R] Model f :=
  (Ideal.Quotient.liftₐ _
    ((Algebra.TensorProduct.map (.id (R ⧸ I) (R ⧸ I)) (Ideal.Quotient.mkₐ R _)).comp
      (MvPolynomial.algebraTensorAlgEquiv R (R ⧸ I)).symm.toAlgHom) <| by
    simp_rw [← RingHom.mem_ker, ← SetLike.le_def]
    rw [← P.span_range_relation_eq_ker, Ideal.span_le]
    rintro a ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, tensor_relation I P f hf]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_span_range, tmul_zero]).comp
    (P.quotientEquiv.restrictScalars (R ⧸ I)).symm.toAlgHom

@[simp]
lemma tensorModelInv_aeval (x : MvPolynomial ι R) :
    tensorModelInv I P f hf (MvPolynomial.aeval P.val x) =
      1 ⊗ₜ[R] Ideal.Quotient.mk _ x := by
  rw [← MvPolynomial.aeval_map_algebraMap (R ⧸ I),
    ← Algebra.Generators.algebraMap_apply, ← Algebra.Presentation.quotientEquiv_mk]
  have h : (MvPolynomial.algebraTensorAlgEquiv R (R ⧸ I)).symm
      (MvPolynomial.map (Ideal.Quotient.mk I) x) = 1 ⊗ₜ[R] x :=
    MvPolynomial.algebraTensorAlgEquiv_symm_map R (R ⧸ I) x
  simp [tensorModelInv, -Algebra.Presentation.quotientEquiv_symm,
    -Algebra.Presentation.quotientEquiv_mk, h]

lemma tensorModelHom_comp :
    (tensorModelHom I P f hf).comp (tensorModelInv I P f hf) =
      AlgHom.id (R ⧸ I) Sbar := by
  have h : Function.Surjective
      ((P.quotientEquiv.restrictScalars (R ⧸ I)).toAlgHom.comp
        (Ideal.Quotient.mkₐ _ _)) :=
    (P.quotientEquiv.restrictScalars (R ⧸ I)).surjective.comp Ideal.Quotient.mk_surjective
  simp only [← AlgHom.cancel_right h, tensorModelInv, AlgHom.id_comp]
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc,
    ← AlgHom.comp_assoc _ _ (Ideal.Quotient.mkₐ (R ⧸ I) P.ker),
    AlgEquiv.symm_comp, AlgHom.id_comp]
  ext x
  simp

lemma tensorModelInv_comp :
    (tensorModelInv I P f hf).comp (tensorModelHom I P f hf) =
      AlgHom.id (R ⧸ I) _ := by
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- The specified model has the required reduction. Both maps are explicit. -/
noncomputable def tensorModelEquiv : (R ⧸ I) ⊗[R] Model f ≃ₐ[R ⧸ I] Sbar :=
  AlgEquiv.ofAlgHom (tensorModelHom I P f hf) (tensorModelInv I P f hf)
    (tensorModelHom_comp I P f hf) (tensorModelInv_comp I P f hf)

@[simp]
lemma tensorModelEquiv_tmul (x : R ⧸ I) (y : MvPolynomial ι R) :
    tensorModelEquiv I P f hf (x ⊗ₜ[R] Ideal.Quotient.mk _ y) =
      algebraMap (R ⧸ I) Sbar x * MvPolynomial.aeval P.val y := rfl

end TensorModel

/-- The lifted equations become étale after inverting their Jacobian. Only the
finite relation-to-variable injection and relative dimension enter this assertion. -/
theorem lift_etale [Finite ι] [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial ι R) (m : σ → ι) (hm : Function.Injective m)
    (hdim : Nat.card ι - Nat.card σ = 0) : Algebra.Etale R (Lift f m) := by
  classical
  let PR : Algebra.PreSubmersivePresentation R (Model f) ι σ :=
    Algebra.PreSubmersivePresentation.naive m hm
  let a : Model f := Ideal.Quotient.mk _ (jacobian f m)
  have ha : PR.jacobian = a := by
    rw [PR.jacobian_eq_jacobiMatrix_det]
    change Ideal.Quotient.mk _ PR.jacobiMatrix.det = _
    congr 1
    unfold jacobian
    congr 1
    funext i j
    exact PR.jacobiMatrix_apply i j
  let Qloc : Algebra.SubmersivePresentation (Model f) (Lift f m) Unit Unit :=
    Algebra.SubmersivePresentation.localizationAway (Lift f m) a
  let Qpre : Algebra.PreSubmersivePresentation R (Lift f m) (Unit ⊕ ι) (Unit ⊕ σ) :=
    Qloc.toPreSubmersivePresentation.comp PR
  have hQjac : IsUnit Qpre.jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def, ha]
    have ha' : IsUnit (algebraMap (Model f) (Lift f m) a) := by
      have hq := Qloc.jacobian_isUnit
      have hq' : Qloc.jacobian = algebraMap (Model f) (Lift f m) a := by
        change (Algebra.PreSubmersivePresentation.localizationAway (Lift f m) a).jacobian = _
        simp
      rw [hq'] at hq
      exact hq
    exact ha'.mul Qloc.jacobian_isUnit
  let Q : Algebra.SubmersivePresentation R (Lift f m) (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := Qpre
      jacobian_isUnit := hQjac }
  have hQdim : Q.dimension = 0 := by
    change Qpre.dimension = 0
    rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
    have hqdim : Qloc.dimension = 0 := by
      change (Algebra.PreSubmersivePresentation.localizationAway (Lift f m) a).dimension = 0
      simp [Algebra.Presentation.dimension]
    have hPRdim : PR.dimension = 0 := hdim
    simp [hqdim, hPRdim]
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 R (Lift f m) :=
    Q.isStandardSmoothOfRelativeDimension hQdim
  exact (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero).mpr inferInstance

variable (I : Ideal R) {Sbar : Type v} [CommRing Sbar]
  [Algebra (R ⧸ I) Sbar] [Algebra R Sbar] [IsScalarTower R (R ⧸ I) Sbar]
  [Fintype σ] [DecidableEq σ]
  (P : Algebra.SubmersivePresentation (R ⧸ I) Sbar ι σ)
  (f : σ → MvPolynomial ι R)
  (hf : ∀ j, MvPolynomial.map (algebraMap R (R ⧸ I)) (f j) = P.relation j)

omit [Algebra R Sbar] [IsScalarTower R (R ⧸ I) Sbar] in
include hf in
lemma map_jacobian :
    MvPolynomial.map (algebraMap R (R ⧸ I)) (jacobian f P.map) =
      P.jacobiMatrix.det := by
  rw [jacobian, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rw [← MvPolynomial.pderiv_map, hf]

include hf in
lemma aeval_jacobian :
    MvPolynomial.aeval P.val (jacobian f P.map) = P.jacobian := by
  rw [← MvPolynomial.aeval_map_algebraMap (R ⧸ I), map_jacobian I P f hf,
    P.jacobian_eq_jacobiMatrix_det, Algebra.Generators.algebraMap_apply]

/-- Reducing the explicit Jacobian localization recovers the original algebra.
The equivalences used here are the canonical quotient, tensor and localization maps. -/
noncomputable def reductionEquiv :
    (Lift f P.map ⧸ Ideal.map (algebraMap R (Lift f P.map)) I) ≃ₐ[R ⧸ I] Sbar := by
  let a : Model f := Ideal.Quotient.mk _ (jacobian f P.map)
  let e₀ := tensorModelEquiv I P.toPresentation f hf
  let t := (1 : R ⧸ I) ⊗ₜ[R] a
  have he₀a : e₀ ((1 : R ⧸ I) ⊗ₜ[R] a) = P.jacobian := by
    rw [tensorModelEquiv_tmul]
    simpa using aeval_jacobian I P f hf
  let e₁ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Lift f P.map) I
  let e₂ := IsLocalization.Away.tensorProductEquivTMulRight
    R (R ⧸ I) a (Lift f P.map)
  have hmap : Submonoid.map (e₀ : _ →* _) (Submonoid.powers t) =
      Submonoid.powers P.jacobian := by
    rw [Submonoid.map_powers]
    simp [t, he₀a]
  let e₃ := IsLocalization.algEquivOfAlgEquiv
    (Localization.Away t) (Localization.Away P.jacobian) e₀ hmap
  letI : IsLocalization.Away P.jacobian Sbar :=
    IsLocalization.away_of_isUnit_of_bijective Sbar P.jacobian_isUnit
      Function.bijective_id
  let e₄ : Localization.Away P.jacobian ≃ₐ[R ⧸ I] Sbar :=
    (Localization.algEquiv (Submonoid.powers P.jacobian) Sbar).restrictScalars (R ⧸ I)
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end QuotientLift

variable {R : Type u} [CommRing R] (I : Ideal R) {Sbar : Type v}
variable [CommRing Sbar] [Algebra (R ⧸ I) Sbar] [Algebra.Etale (R ⧸ I) Sbar]

/-- A quotient etale algebra admits an etale lift to the base ring, with its reduction identified
by an algebra equivalence over `R ⧸ I`.  The witness is existential source data rather than a
chosen construction, so no noncanonical lift is exposed as a public definition. -/
@[stacks 04D1 "etale lift over a quotient"]
theorem exists_lift_of_quotient :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S),
      Nonempty ((S ⧸ Ideal.map (algebraMap R S) I) ≃ₐ[R ⧸ I] Sbar) := by
  classical
  letI : Algebra R Sbar :=
    ((algebraMap (R ⧸ I) Sbar).comp (Ideal.Quotient.mk I)).toAlgebra
  letI : IsScalarTower R (R ⧸ I) Sbar :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      rfl)
  letI hstd : Algebra.IsStandardSmoothOfRelativeDimension 0 (R ⧸ I) Sbar :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero).mp inferInstance
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := R ⧸ I) (S := Sbar)
  letI : Finite σ := hσ
  letI : Finite ι := hι
  letI : Fintype σ := Fintype.ofFinite σ
  letI : DecidableEq σ := Classical.decEq σ
  have hsurj : Function.Surjective
      (MvPolynomial.map (algebraMap R (R ⧸ I)) :
        MvPolynomial ι R → MvPolynomial ι (R ⧸ I)) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  choose f hf using fun j : σ ↦ hsurj (P.relation j)
  let S := QuotientLift.Lift f P.map
  letI : Algebra.Etale R S := QuotientLift.lift_etale f P.map P.map_inj hP
  let eOrig := QuotientLift.reductionEquiv I P f hf
  let eUL : ULift.{v} S ≃ₐ[R] S := ULift.algEquiv
  letI : Algebra.Etale R (ULift.{v} S) :=
    Algebra.Etale.of_equiv eUL.symm
  have hI : Ideal.map (algebraMap R S) I =
      (Ideal.map (algebraMap R (ULift.{v} S)) I).map (eUL : _ →+* _) := by
    rw [Ideal.map_map]
    congr 1
  let eQ₀ := Ideal.quotientEquivAlg
    (Ideal.map (algebraMap R (ULift.{v} S)) I)
    (Ideal.map (algebraMap R S) I) eUL hI
  let eQ : (ULift.{v} S ⧸ Ideal.map (algebraMap R (ULift.{v} S)) I) ≃ₐ[R ⧸ I]
      (S ⧸ Ideal.map (algebraMap R S) I) :=
    eQ₀.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  exact ⟨ULift.{v} S, inferInstance, inferInstance, inferInstance,
    ⟨eQ.trans eOrig⟩⟩

end Algebra.Etale
