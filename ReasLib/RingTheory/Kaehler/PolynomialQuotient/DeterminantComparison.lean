module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.ShortExact
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
public import ReasLib.RingTheory.Kaehler.AbsoluteTransitivity
public import ReasLib.RingTheory.Kaehler.Quotient

/-!
# Determinant Comparison for Square Polynomial Quotients

This module constructs the conormal basis and determinant comparison maps for a
quasi-finite quotient of an `n`-variable polynomial algebra by `n` displayed
relations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ShortComplex.ShortExact
open scoped KaehlerDifferential Module.Determinant TensorProduct

noncomputable section

universe u

namespace Algebra.PolynomialQuotientDifferentials

variable (A : Type u) [CommRing A] (n : ℕ)
variable (f : Fin n → MvPolynomial (Fin n) A)


/-- The naive presentation of a quasi-finite square polynomial quotient is a
relative global complete intersection presentation. -/
theorem naivePresentation_isRelativeGlobalCompleteIntersection
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Algebra.Presentation.IsRelativeGlobalCompleteIntersection
      (Algebra.Presentation.naive : Algebra.Presentation A
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) (Fin n) (Fin n)) := by
  intro p hp
  haveI := PrimeSpectrum.nonempty_iff_nontrivial.mp hp
  refine ⟨le_rfl, ?_⟩
  simpa [Algebra.Presentation.dimension] using
    (ringKrullDimZero_iff_ringKrullDim_eq_zero
      (R := p.asIdeal.Fiber
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)))).mp inferInstance

/-- A quasi-finite square polynomial quotient is a relative global complete
intersection over its coefficient ring. -/
instance relativeGlobalCompleteIntersection
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Algebra.IsRelativeGlobalCompleteIntersection A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) := by
  exact Algebra.Presentation.toIsRelativeGlobalCompleteIntersection
    (naivePresentation_isRelativeGlobalCompleteIntersection A n f)

/-- The displayed relation classes are linearly independent in the conormal
module of a quasi-finite square polynomial quotient. -/
theorem conormalGenerators_linearIndependent
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    LinearIndependent (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      (fun i ↦ (Ideal.span (Set.range f)).toCotangent
        ⟨f i, Ideal.subset_span (Set.mem_range_self i)⟩) := by
  obtain ⟨b, hb⟩ :=
    Algebra.Presentation.IsRelativeGlobalCompleteIntersection.exists_basisCotangent_naive
      (naivePresentation_isRelativeGlobalCompleteIntersection A n f)
  simpa only [← hb] using b.linearIndependent

/-- The displayed relation classes span the conormal module of a quasi-finite
square polynomial quotient. -/
theorem conormalGenerators_span
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Submodule.span (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (Set.range fun i ↦ (Ideal.span (Set.range f)).toCotangent
          ⟨f i, Ideal.subset_span (Set.mem_range_self i)⟩) = ⊤ := by
  let I := Ideal.span (Set.range f)
  let T := Submodule.span (MvPolynomial (Fin n) A ⧸ I)
    (Set.range fun i ↦ I.toCotangent
      ⟨f i, Ideal.subset_span (Set.mem_range_self i)⟩)
  suffices h : ∀ (x : MvPolynomial (Fin n) A) (hx : x ∈ I),
      I.toCotangent ⟨x, hx⟩ ∈ T by
    apply top_unique
    intro x _
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    exact h x x.property
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero =>
    rw [show (⟨0, _⟩ : I) = 0 from Subtype.ext rfl, map_zero]
    exact T.zero_mem
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : I) = ⟨x, hx⟩ + ⟨y, hy⟩ from Subtype.ext rfl,
      map_add]
    exact T.add_mem ihx ihy
  | smul a x hx ih =>
    rw [show (⟨a • x, _⟩ : I) = a • (⟨x, hx⟩ : I) from Subtype.ext rfl,
      map_smul]
    convert T.smul_mem (Ideal.Quotient.mk I a) ih using 1
    exact (IsScalarTower.algebraMap_smul
      (R := MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ I) a
      (I.toCotangent ⟨x, hx⟩)).symm

/-- The displayed relation classes form the canonical basis of the conormal
module of a quasi-finite square polynomial quotient. -/
noncomputable def conormalBasis
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Module.Basis (Fin n)
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      (Ideal.span (Set.range f)).Cotangent :=
  Module.Basis.mk (conormalGenerators_linearIndependent A n f)
    (conormalGenerators_span A n f).ge

/-- The conormal module of a quasi-finite square polynomial quotient is free. -/
instance conormalFree
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Module.Free (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      (Ideal.span (Set.range f)).Cotangent := by
  exact Module.Free.of_basis (conormalBasis A n f)

/-- The conormal module of a quasi-finite square polynomial quotient is finite. -/
instance conormalFinite
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Module.Finite (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      (Ideal.span (Set.range f)).Cotangent := by
  exact Module.Finite.of_basis (conormalBasis A n f)

/-- Relative polynomial differentials remain finite after passage to the quotient. -/
instance relativePolynomialDifferentialsFinite :
    Module.Finite (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[MvPolynomial (Fin n) A]
        Ω[MvPolynomial (Fin n) A⁄A]) := by
  exact Module.Finite.of_basis
    (Algebra.TensorProduct.basis
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      (KaehlerDifferential.mvPolynomialBasis A (Fin n)))

/-- The conormal module and the relative polynomial differential module of a quasi-finite
square presentation have the same rank. -/
theorem conormal_finrank_eq
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    Module.finrank (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (Ideal.span (Set.range f)).Cotangent =
      Module.finrank (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[MvPolynomial (Fin n) A]
          Ω[MvPolynomial (Fin n) A⁄A]) := by
  nontriviality (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
  rw [Module.finrank_eq_card_basis (conormalBasis A n f),
    Module.finrank_eq_card_basis
      (Algebra.TensorProduct.basis
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (KaehlerDifferential.mvPolynomialBasis A (Fin n)))]

/-- The absolute and relative conormal maps form the commuting square below the
absolute Kähler transitivity row. -/
theorem conormal_comm
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
        ModuleCat.ofHom
          (KaehlerDifferential.Quotient.conormalToQuotient (Ideal.span (Set.range f))) ≫
        (KaehlerDifferential.AbsoluteTransitivity.complex A
          (MvPolynomial (Fin n) A)
          (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))).g =
      ModuleCat.ofHom
        (KaehlerDifferential.Quotient.conormalToQuotient (Ideal.span (Set.range f))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (Ideal.span (Set.range f)).toCotangent_surjective x
  change ((KaehlerDifferential.map ℤ A (MvPolynomial (Fin n) A)
    (MvPolynomial (Fin n) A)).baseChange
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)))
      (KaehlerDifferential.Quotient.conormalToQuotient _
        ((Ideal.span (Set.range f)).toCotangent x)) =
    KaehlerDifferential.Quotient.conormalToQuotient (R := A) _
      ((Ideal.span (Set.range f)).toCotangent x)
  simp [KaehlerDifferential.Quotient.conormalToQuotient_toCotangent,
    LinearMap.baseChange_tmul]

/-- The cokernel of the absolute conormal map is canonically the module of absolute
Kähler differentials of the quotient. -/
noncomputable def absoluteCotangentEquiv :
    (cokernel (ModuleCat.ofHom
        (@KaehlerDifferential.Quotient.conormalToQuotient ℤ (MvPolynomial (Fin n) A)
          inferInstance inferInstance inferInstance (Ideal.span (Set.range f)) :
          (Ideal.span (Set.range f)).Cotangent →ₗ[
            MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
            (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[
              MvPolynomial (Fin n) A] Ω[MvPolynomial (Fin n) A⁄ℤ])) :
      ModuleCat (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))) ≃ₗ[
      MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
        Ω[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))⁄ℤ] :=
  let hExact : Function.Exact
      (KaehlerDifferential.Quotient.conormalToQuotient (Ideal.span (Set.range f)))
      (KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))) :=
    KaehlerDifferential.Quotient.conormalToQuotient_exact (Ideal.span (Set.range f))
  (ModuleCat.cokernelIsoRangeQuotient
      (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
        (Ideal.span (Set.range f))))).toLinearEquiv ≪≫ₗ
    (hExact.linearEquivOfSurjective
      (KaehlerDifferential.mapBaseChange_surjective ℤ (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        Ideal.Quotient.mk_surjective))

/-- The canonical cokernel equivalence is induced by Kähler base change. -/
theorem absoluteCotangentEquiv_comp_π :
    (absoluteCotangentEquiv A n f).toLinearMap.comp
        (cokernel.π (ModuleCat.ofHom
          (KaehlerDifferential.Quotient.conormalToQuotient (Ideal.span (Set.range f))))).hom =
      KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) := by
  apply LinearMap.ext
  intro x
  have hπ := ConcreteCategory.congr_hom
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
      (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
        (R := ℤ) (Ideal.span (Set.range f))))) x
  change (ModuleCat.cokernelIsoRangeQuotient
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))).toLinearEquiv
    ((cokernel.π (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))).hom x) = Submodule.Quotient.mk x at hπ
  dsimp [absoluteCotangentEquiv]
  rw [hπ]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The inverse cokernel equivalence identifies base differentials with their
image in the cokernel of the absolute conormal map. -/
theorem absoluteCotangentEquiv_symm_comp_baseChange :
    (absoluteCotangentEquiv A n f).symm.toLinearMap.comp
        (KaehlerDifferential.mapBaseChange ℤ A
          (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))) =
      (cokernel.π (ModuleCat.ofHom
        (KaehlerDifferential.Quotient.conormalToQuotient
          (R := ℤ) (Ideal.span (Set.range f))))).hom.comp
        (KaehlerDifferential.tensorMapBaseChange ℤ A (MvPolynomial (Fin n) A)
          (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))) := by
  have ht : (KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin n) A)
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))).comp
      (KaehlerDifferential.tensorMapBaseChange ℤ A (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))) =
      KaehlerDifferential.mapBaseChange ℤ A
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) := by
    apply LinearMap.restrictScalars_injective A
    apply _root_.TensorProduct.ext
    apply LinearMap.ext
    intro b
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (KaehlerDifferential.tensorMapBaseChange ℤ A (MvPolynomial (Fin n) A)
          (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
          (b ⊗ₜ[A] KaehlerDifferential.D ℤ A a)) =
      KaehlerDifferential.mapBaseChange ℤ A
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (b ⊗ₜ[A] KaehlerDifferential.D ℤ A a)
    simp only [KaehlerDifferential.tensorMapBaseChange_tmul,
      KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
      ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))]
  apply LinearMap.ext
  intro x
  apply (absoluteCotangentEquiv A n f).injective
  change (absoluteCotangentEquiv A n f)
      ((absoluteCotangentEquiv A n f).symm
        (KaehlerDifferential.mapBaseChange ℤ A _ x)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun ht x).symm.trans
    (LinearMap.congr_fun (absoluteCotangentEquiv_comp_π A n f)
      (KaehlerDifferential.tensorMapBaseChange ℤ A (MvPolynomial (Fin n) A) _ x)).symm

/-- The determinant comparison map from absolute differential forms of a
quasi-finite square polynomial quotient to base forms and the determinant of
its two-term conormal complex. -/
noncomputable def comparison
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))]
    (p : ℕ) :
    (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        Ω[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))⁄ℤ]).exteriorPower p →ₗ[
      MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
      (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
          ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])).exteriorPower p ⊗[
        MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
        (det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
            ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
              (Ideal.span (Set.range f)).Cotangent) →ₗ[
          MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
          det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
            ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
              ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[
                MvPolynomial (Fin n) A] Ω[MvPolynomial (Fin n) A⁄A]))) :=
  (exteriorComparison
      (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
      (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
        (Ideal.span (Set.range f))))
      (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
        (Ideal.span (Set.range f))))
      (conormal_comm A n f) (conormal_finrank_eq A n f) p).comp
    (ModuleCat.exteriorPower.map
      (ModuleCat.ofHom (absoluteCotangentEquiv A n f).symm.toLinearMap) p).hom

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- In degree zero, the comparison sends the exterior unit to the discriminant
of the two-term conormal complex. -/
theorem comparison_zero
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))] :
    comparison A n f 0
        (ModuleCat.exteriorPower.oneLinear
          (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
            Ω[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))⁄ℤ]) 1) =
      ModuleCat.exteriorPower.oneLinear
          (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
            ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])) 1 ⊗ₜ[
        MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
        ModuleCat.twoTermDiscriminant
          (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
            (Ideal.span (Set.range f))))
          (conormal_finrank_eq A n f) := by
  have hunit := ConcreteCategory.congr_hom
    (ModuleCat.exteriorPower.one_naturality
      (ModuleCat.ofHom (absoluteCotangentEquiv A n f).symm.toLinearMap))
    (1 : MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
  exact (congrArg (exteriorComparison
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f) 0) hunit).trans
    (exteriorComparison_zero
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The comparison maps commute with left exterior multiplication by absolute
forms pulled back from the coefficient ring. -/
theorem comparison_wedge
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))]
    (q p : ℕ)
    (ω : (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])).exteriorPower q)
    (η : (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
      Ω[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))⁄ℤ]).exteriorPower p) :
    comparison A n f (q + p)
        (ModuleCat.exteriorPower.mul
          (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
            Ω[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))⁄ℤ]) q p
          (ModuleCat.exteriorPower.map
              (ModuleCat.ofHom (KaehlerDifferential.mapBaseChange ℤ A
                (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)))) q ω ⊗ₜ η)) =
      _root_.TensorProduct.map
          (ModuleCat.exteriorPower.mul
            (ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
              ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])) q p).hom
          LinearMap.id
        ((_root_.TensorProduct.assoc (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
          ((ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
            ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])).exteriorPower q)
          ((ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
            ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])).exteriorPower p)
          (det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
              ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
                (Ideal.span (Set.range f)).Cotangent) →ₗ[
            MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
            det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
              ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
                ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[
                  MvPolynomial (Fin n) A] Ω[MvPolynomial (Fin n) A⁄A])))).symm
          (ω ⊗ₜ comparison A n f p η)) := by
  let S := KaehlerDifferential.AbsoluteTransitivity.complex A (MvPolynomial (Fin n) A)
    (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
  let dL := ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
    (R := ℤ) (Ideal.span (Set.range f)))
  let g := ModuleCat.ofHom (absoluteCotangentEquiv A n f).symm.toLinearMap
  let b := ModuleCat.ofHom (KaehlerDifferential.mapBaseChange ℤ A
    (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)))
  have hmap := congrArg (_root_.exteriorPower.map q)
    (absoluteCotangentEquiv_symm_comp_baseChange A n f)
  rw [_root_.exteriorPower.map_comp] at hmap
  have hnat : ModuleCat.exteriorPower.map g (q + p)
      (ModuleCat.exteriorPower.mul _ q p
        (ModuleCat.exteriorPower.map b q ω ⊗ₜ η)) =
      ModuleCat.exteriorPower.mul (cokernel dL) q p
        (ModuleCat.exteriorPower.map g q (ModuleCat.exteriorPower.map b q ω) ⊗ₜ
          ModuleCat.exteriorPower.map g p η) :=
    (ConcreteCategory.congr_hom (ModuleCat.exteriorPower.mul_naturality g q p)
      (ModuleCat.exteriorPower.map b q ω ⊗ₜ η)).symm
  have hω : ModuleCat.exteriorPower.map g q (ModuleCat.exteriorPower.map b q ω) =
      ModuleCat.exteriorPower.map (S.f ≫ cokernel.π dL) q ω :=
    LinearMap.congr_fun hmap ω
  have hleft := hnat.trans (congrArg (fun x ↦
    ModuleCat.exteriorPower.mul (cokernel dL) q p
      (x ⊗ₜ ModuleCat.exteriorPower.map g p η)) hω)
  exact (congrArg (exteriorComparison
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f) (q + p)) hleft).trans
    (exteriorComparison_wedge
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f) q p ω (ModuleCat.exteriorPower.map g p η))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Composing the comparison with base change on absolute forms is tensor
multiplication by the discriminant of the two-term conormal complex. -/
theorem comparison_comp_baseChange
    [Algebra.QuasiFinite A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))]
    (p : ℕ) :
    (comparison A n f p).comp
        (ModuleCat.exteriorPower.map
          (ModuleCat.ofHom (KaehlerDifferential.mapBaseChange ℤ A
            (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)))) p).hom =
      (TensorProduct.mk (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        ((ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
          ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[A] Ω[A⁄ℤ])).exteriorPower p)
        (det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
            ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
              (Ideal.span (Set.range f)).Cotangent) →ₗ[
          MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)]
          det[(MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))](
            ModuleCat.of (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
              ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ⊗[
                MvPolynomial (Fin n) A] Ω[MvPolynomial (Fin n) A⁄A])))).flip
        (ModuleCat.twoTermDiscriminant
          (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
            (Ideal.span (Set.range f))))
          (conormal_finrank_eq A n f)) := by
  have hmap := congrArg (_root_.exteriorPower.map p)
    (absoluteCotangentEquiv_symm_comp_baseChange A n f)
  rw [_root_.exteriorPower.map_comp] at hmap
  exact (congrArg (fun g ↦ (exteriorComparison
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f) p).comp g) hmap).trans
    (exteriorComparison_comp
    (KaehlerDifferential.AbsoluteTransitivity.shortExact_mvPolynomial A
      (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) n)
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := ℤ) (Ideal.span (Set.range f))))
    (ModuleCat.ofHom (KaehlerDifferential.Quotient.conormalToQuotient
      (R := A) (Ideal.span (Set.range f))))
    (conormal_comm A n f) (conormal_finrank_eq A n f) p)

end Algebra.PolynomialQuotientDifferentials
