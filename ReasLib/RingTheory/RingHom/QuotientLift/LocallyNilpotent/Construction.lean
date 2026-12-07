module

public import ReasLib.RingTheory.RingHom.QuotientLift.LocallyNilpotent
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# The Jacobian construction of an étale lift

Given a finite submersive presentation over `R / I`, lift its relations to `R`,
form their quotient, and invert its Jacobian. This works for every ideal `I`,
so in particular for locally nilpotent ideals without any uniform exponent.
The presentation is explicit input: no algebra is selected from an existence
theorem or an equivalence of categories. The only noncanonical choices are
mathlib's coefficient lifts, whose reductions are proved in `map_relation`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w t

namespace Algebra.Etale.QuotientConstruction

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {S : Type v} [CommRing S] [Algebra (R ⧸ I) S]
variable [Algebra R S] [IsScalarTower R (R ⧸ I) S]

variable {ι : Type w} {σ : Type t} [Finite ι] [Finite σ]

noncomputable local instance : Fintype σ := Fintype.ofFinite σ
noncomputable local instance : DecidableEq σ := Classical.decEq σ
variable (P : Algebra.SubmersivePresentation (R ⧸ I) S ι σ)

local instance : P.HasCoeffs R where
  coeffs_subset_range := by
    intro x _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨r, rfl⟩

/-- The lifted relations, with their prescribed reductions. -/
noncomputable def relation (j : σ) : MvPolynomial ι R :=
  P.toPresentation.relationOfHasCoeffs R j

@[simp]
theorem map_relation (j : σ) :
    MvPolynomial.map (Ideal.Quotient.mk I) (relation I P j) = P.relation j :=
  P.toPresentation.map_relationOfHasCoeffs R j

/-- The polynomial quotient before inverting the Jacobian. -/
abbrev Model := P.toPresentation.ModelOfHasCoeffs R

/-- The standard polynomial quotient is visible without unfolding mathlib's coefficient model. -/
theorem model_eq : Model I P = (MvPolynomial ι R ⧸ Ideal.span (Set.range (relation I P))) := rfl

/-- The lifted presentation, before its Jacobian is inverted. -/
noncomputable abbrev prePresentation : Algebra.PreSubmersivePresentation R (Model I P) ι σ :=
  P.toPreSubmersivePresentation.ofHasCoeffs R

/-- The determinant to be inverted in the lifted polynomial quotient. -/
noncomputable def jacobian : Model I P := (prePresentation I P).jacobian

/-- The actual upstairs algebra: `R[x]/(f)` with the lifted Jacobian inverted. -/
abbrev Ring := Localization.Away (jacobian I P)

/-- A standard presentation of the upstairs algebra, including the inverse-Jacobian variable. -/
noncomputable def presentation :
    Algebra.SubmersivePresentation R (Ring I P) (Unit ⊕ ι) (Unit ⊕ σ) := by
  let Qloc := Algebra.SubmersivePresentation.localizationAway (Ring I P) (jacobian I P)
  let Qpre := Qloc.toPreSubmersivePresentation.comp (prePresentation I P)
  refine { __ := Qpre, jacobian_isUnit := ?_ }
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  have ha : IsUnit (algebraMap (Model I P) (Ring I P) (jacobian I P)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact ha.mul Qloc.jacobian_isUnit

theorem presentation_dimension (hP : P.dimension = 0) :
    (presentation I P).dimension = 0 := by
  change ((Algebra.SubmersivePresentation.localizationAway (Ring I P)
    (jacobian I P)).toPreSubmersivePresentation.comp (prePresentation I P)).dimension = 0
  rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  have hloc : (Algebra.SubmersivePresentation.localizationAway (Ring I P)
      (jacobian I P)).dimension = 0 := by
    change (Algebra.PreSubmersivePresentation.localizationAway (Ring I P)
      (jacobian I P)).dimension = 0
    simp [Algebra.Presentation.dimension]
  have hpre : (prePresentation I P).dimension = 0 := hP
  simp [hloc, hpre]

/-- Dimension zero is needed only for étaleness, not for constructing the ring. -/
theorem etale (hP : P.dimension = 0) : Algebra.Etale R (Ring I P) := by
  letI := (presentation I P).isStandardSmoothOfRelativeDimension
    (presentation_dimension I P hP)
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr inferInstance

/-- Base change of the unlocalized model, evaluated on its original generators. -/
noncomputable abbrev modelEquiv : (R ⧸ I) ⊗[R] Model I P ≃ₐ[R ⧸ I] S :=
  P.toPresentation.tensorModelOfHasCoeffsEquiv R

theorem modelEquiv_jacobian :
    modelEquiv I P ((1 : R ⧸ I) ⊗ₜ[R] jacobian I P) = P.jacobian := by
  have ha : jacobian I P = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs R) := by
    change (prePresentation I P).jacobian = _
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    rfl
  rw [ha]
  change P.toPresentation.tensorModelOfHasCoeffsEquiv R
    ((1 : R ⧸ I) ⊗ₜ[R] Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs R)) = _
  rw [P.toPresentation.tensorModelOfHasCoeffsEquiv_tmul]
  simp

/-- The specified base-change equivalence, built from the model and localization maps. -/
noncomputable def tensorEquiv : (R ⧸ I) ⊗[R] Ring I P ≃ₐ[R ⧸ I] S := by
  let a := jacobian I P
  let t := (1 : R ⧸ I) ⊗ₜ[R] a
  let e₀ := modelEquiv I P
  let e₂ := IsLocalization.Away.tensorProductEquivTMulRight R (R ⧸ I) a (Ring I P)
  have hmap : Submonoid.map (e₀ : _ →* _) (Submonoid.powers t) =
      Submonoid.powers P.jacobian := by
    rw [Submonoid.map_powers]
    simp [t, a, e₀, modelEquiv_jacobian]
  let e₃ := IsLocalization.algEquivOfAlgEquiv
    (Localization.Away t) (Localization.Away P.jacobian) e₀ hmap
  letI : IsLocalization.Away P.jacobian S :=
    IsLocalization.away_of_isUnit_of_bijective S P.jacobian_isUnit Function.bijective_id
  let e₄ : Localization.Away P.jacobian ≃ₐ[R ⧸ I] S :=
    (Localization.algEquiv (Submonoid.powers P.jacobian) S).restrictScalars (R ⧸ I)
  exact e₂.trans (e₃.trans e₄)

/-- Reduction of the actual constructed ring, rather than a map chosen existentially. -/
noncomputable def reduction : Ring I P →ₐ[R] S :=
  ((tensorEquiv I P).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem reduction_model_mk (p : MvPolynomial ι R) :
    reduction I P (algebraMap (Model I P) (Ring I P) (Ideal.Quotient.mk _ p)) =
      MvPolynomial.aeval P.val p := by
  letI : IsLocalization.Away P.jacobian S :=
    IsLocalization.away_of_isUnit_of_bijective S P.jacobian_isUnit Function.bijective_id
  change (tensorEquiv I P)
    ((1 : R ⧸ I) ⊗ₜ[R] algebraMap (Model I P) (Ring I P) (Ideal.Quotient.mk _ p)) = _
  simp only [tensorEquiv, AlgEquiv.trans_apply]
  rw [IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq]
  simp only [modelEquiv,
    Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul]
  exact (Localization.algEquiv (Submonoid.powers P.jacobian) S).commutes _

@[simp]
theorem reduction_algebraMap (r : R) :
    reduction I P (algebraMap R (Ring I P) r) =
      algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r) := by
  rw [(reduction I P).commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) S]
  rfl

@[simp]
theorem tensorEquiv_tmul (r : R ⧸ I) (s : Ring I P) :
    tensorEquiv I P (r ⊗ₜ[R] s) = algebraMap (R ⧸ I) S r * reduction I P s := by
  calc
    _ = tensorEquiv I P (r • ((1 : R ⧸ I) ⊗ₜ[R] s)) := by
      congr 1
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = _ := by rw [map_smul, Algebra.smul_def]; rfl

/-- The quotient comparison uses the canonical quotient/tensor equivalence. -/
noncomputable def quotientEquiv :
    (Ring I P ⧸ Ideal.map (algebraMap R (Ring I P)) I) ≃ₐ[R ⧸ I] S :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Ring I P) I).trans (tensorEquiv I P)

@[simp]
theorem quotientEquiv_mk (s : Ring I P) :
    quotientEquiv I P (Ideal.Quotient.mk _ s) = reduction I P s := by
  change tensorEquiv I P
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Ring I P) I
      (Ideal.Quotient.mk _ s)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  rfl

theorem reduction_surjective : Function.Surjective (reduction I P) := by
  intro s
  obtain ⟨t, rfl⟩ := (quotientEquiv I P).surjective s
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  exact ⟨a, (quotientEquiv_mk I P a).symm⟩

theorem ker_reduction : RingHom.ker (reduction I P).toRingHom =
    Ideal.map (algebraMap R (Ring I P)) I := by
  ext s
  change reduction I P s = 0 ↔ s ∈ Ideal.map (algebraMap R (Ring I P)) I
  rw [← quotientEquiv_mk I P, ← map_zero (quotientEquiv I P),
    (quotientEquiv I P).injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

section Hom

variable {T : Type*} [CommRing T] [Algebra (R ⧸ I) T]
variable [Algebra R T] [IsScalarTower R (R ⧸ I) T]
variable {ι' σ' : Type*} [Finite ι'] [Finite σ']
variable (P' : Algebra.SubmersivePresentation (R ⧸ I) T ι' σ')

/-- Lift a map between the original algebras to the constructed algebras.
Only the source upstairs must be étale. The target is used through its actual
surjective reduction, whose kernel is locally nilpotent. -/
noncomputable def liftHom (hP : P.dimension = 0) (hI : I.IsLocallyNilpotent)
    (f : S →ₐ[R ⧸ I] T) : Ring I P →ₐ[R] Ring I P' := by
  letI := etale I P hP
  exact Algebra.Smooth.liftOfSurjectiveOfLocallyNilpotent
    ((f.restrictScalars R).comp (reduction I P)) (reduction I P')
    (reduction_surjective I P') (by rw [ker_reduction]; exact hI.map _)

@[simp]
theorem reduction_comp_liftHom (hP : P.dimension = 0) (hI : I.IsLocallyNilpotent)
    (f : S →ₐ[R ⧸ I] T) :
    (reduction I P').comp (liftHom I P P' hP hI f) =
      (f.restrictScalars R).comp (reduction I P) := by
  letI := etale I P hP
  exact Algebra.Smooth.comp_liftOfSurjectiveOfLocallyNilpotent
    ((f.restrictScalars R).comp (reduction I P)) (reduction I P')
    (reduction_surjective I P') (by rw [ker_reduction]; exact hI.map _)

theorem liftHom_unique (hP : P.dimension = 0) (hI : I.IsLocallyNilpotent)
    (f : S →ₐ[R ⧸ I] T) (g : Ring I P →ₐ[R] Ring I P')
    (hg : (reduction I P').comp g = (f.restrictScalars R).comp (reduction I P)) :
    g = liftHom I P P' hP hI f := by
  letI := etale I P hP
  exact Algebra.Smooth.liftOfSurjectiveOfLocallyNilpotent_unique
    ((f.restrictScalars R).comp (reduction I P)) (reduction I P')
    (reduction_surjective I P') (by rw [ker_reduction]; exact hI.map _) g hg

end Hom

end Algebra.Etale.QuotientConstruction
