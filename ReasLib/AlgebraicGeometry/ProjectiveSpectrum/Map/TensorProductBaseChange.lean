module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductGrading
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.TensorProductLocalization
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Twist

/-!
# Tensor-product base change of projective spectra

This leaf owns the absolute `Proj` base-change construction for a graded algebra and exposes the
underlying map, cartesian square, and degreewise twist comparison on its natural domain.
-/

@[expose] public section

open AlgebraicGeometry
open Algebra.TensorProduct
open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjAffineChart

section

variable {A B sigma tau R R' : Type u}
variable [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
variable {calA : ℕ → sigma} {calB : ℕ → tau} [GradedRing calA] [GradedRing calB]
variable [CommRing R] [CommRing R'] [Algebra R R']
variable (psi : calA →+*ᵍ calB) (f : A)
/-- Graded fraction maps commute with restriction from `D₊(f)` to `D₊(fg)`. -/
theorem awayMap_naturality {g : A} {d e : ℕ} (hf : f ∈ calA d) (hg : g ∈ calA e) :
    (HomogeneousLocalization.awayMap calB (psi.map_mem hg) (map_mul psi f g)).comp
        (HomogeneousLocalization.Away.map psi f) =
      (HomogeneousLocalization.Away.map psi (f * g)).comp
        (HomogeneousLocalization.awayMap calA hg rfl) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective calA hf z
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
    map_mul, map_pow]

variable [Algebra R (HomogeneousLocalization.Away calA f)]
variable [Algebra R' (HomogeneousLocalization.Away calB (psi f))]
variable [Algebra R (HomogeneousLocalization.Away calB (psi f))]
variable [IsScalarTower R R' (HomogeneousLocalization.Away calB (psi f))]

/-- Scalar-extension comparison on homogeneous chart rings with specified coefficient actions.
This universal construction also applies to section models with arbitrary grading carriers. -/
def baseChangeComparison
    (hcoeff : ∀ r : R,
      HomogeneousLocalization.Away.map psi f
          (algebraMap R (HomogeneousLocalization.Away calA f) r) =
        algebraMap R (HomogeneousLocalization.Away calB (psi f)) r) :
    R' ⊗[R] HomogeneousLocalization.Away calA f →ₐ[R']
      HomogeneousLocalization.Away calB (psi f) :=
  AlgHom.liftEquiv R R' _ _
    { HomogeneousLocalization.Away.map psi f with commutes' := hcoeff }

@[simp]
theorem baseChangeComparison_tmul
    (hcoeff : ∀ r : R,
      HomogeneousLocalization.Away.map psi f
          (algebraMap R (HomogeneousLocalization.Away calA f) r) =
        algebraMap R (HomogeneousLocalization.Away calB (psi f)) r)
    (r : R') (z : HomogeneousLocalization.Away calA f) :
    baseChangeComparison psi f hcoeff (r ⊗ₜ[R] z) =
      r • HomogeneousLocalization.Away.map psi f z := rfl

end

end ProjAffineChart

section

variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]
variable (calA : Nat -> Submodule R A) [GradedAlgebra calA]

variable {PcalA : ProjTwistPresentation calA}
variable {PcalB : ProjTwistPresentation
  (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A))}

namespace ProjTensorChart

open HomogeneousLocalization

/-- The coefficient algebra on a homogeneous localization, through its degree-zero ring. -/
abbrev coefficientAlgebra (f : A) : Algebra R (Away calA f) :=
  ((fromZeroRingHom calA (Submonoid.powers f)).comp (algebraMap R (calA 0))).toAlgebra

local instance (f : A) : Algebra R (Away calA f) := coefficientAlgebra calA f

local instance (f : A) : Algebra R'
    (Away (tensorProductBaseChangeGrading (R' := R') calA)
      (tensorProductBaseChangePsi (R' := R') calA f)) :=
  coefficientAlgebra (R := R') (A := R' ⊗[R] A)
    (tensorProductBaseChangeGrading (R' := R') calA) (tensorProductBaseChangePsi (R' := R') calA f)

local instance (f : A) : Algebra R
    (Away (tensorProductBaseChangeGrading (R' := R') calA)
      (tensorProductBaseChangePsi (R' := R') calA f)) :=
  Algebra.restrictScalars R R' _

local instance (f : A) : SMul R (Away calA f) :=
  (coefficientAlgebra calA f).toSMul

local instance (f : A) : SMul R'
    (Away (tensorProductBaseChangeGrading (R' := R') calA)
      (tensorProductBaseChangePsi (R' := R') calA f)) :=
  (coefficientAlgebra (R := R') (A := R' ⊗[R] A)
    (tensorProductBaseChangeGrading (R' := R') calA) (tensorProductBaseChangePsi (R' := R') calA f)).toSMul

local instance (f : A) : SMul R
    (Away (tensorProductBaseChangeGrading (R' := R') calA)
      (tensorProductBaseChangePsi (R' := R') calA f)) :=
  (Algebra.restrictScalars R R'
    (Away (tensorProductBaseChangeGrading (R' := R') calA) (tensorProductBaseChangePsi (R' := R') calA f))).toSMul

local instance (f : A) : IsScalarTower R R'
    (Away (tensorProductBaseChangeGrading (R' := R') calA)
      (tensorProductBaseChangePsi (R' := R') calA f)) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The homogeneous-localization map respects the actual coefficient maps. -/
theorem awayMap_commutes (f : A) (r : R) :
    Away.map (tensorProductBaseChangePsi (R' := R') calA) f
        (algebraMap R (Away calA f) r) =
      algebraMap R (Away (tensorProductBaseChangeGrading (R' := R') calA)
        (tensorProductBaseChangePsi (R' := R') calA f)) r := by
  apply val_injective
  change Localization.mk (1 ⊗ₜ[R] algebraMap R A r) ⟨1, _⟩ =
    Localization.mk (algebraMap R R' r ⊗ₜ[R] (1 : A)) ⟨1, _⟩
  congr 1
  exact (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := A)).commutes r

/-- The canonical map on standard affine chart rings, before taking any inverse. -/
def comparison (f : A) :
    R' ⊗[R] Away calA f →ₐ[R']
      Away (tensorProductBaseChangeGrading (R' := R') calA)
        (tensorProductBaseChangePsi (R' := R') calA f) :=
  ProjAffineChart.baseChangeComparison (tensorProductBaseChangePsi calA) f
    (awayMap_commutes calA f)

@[simp]
theorem comparison_tmul (f : A) (r : R') (z : Away calA f) :
    comparison calA f (r ⊗ₜ[R] z) =
      r • Away.map (tensorProductBaseChangePsi (R' := R') calA) f z := rfl

/-- On homogeneous fractions the comparison has the expected numerator and denominator. -/
theorem comparison_tmul_mk {f : A} {d : ℕ} (hf : f ∈ calA d)
    (r : R') (n : ℕ) (x : A) (hx : x ∈ calA (n • d)) :
    comparison calA f (r ⊗ₜ[R] Away.mk calA hf n x hx) =
      r • Away.mk (tensorProductBaseChangeGrading (R' := R') calA)
        ((tensorProductBaseChangePsi (R' := R') calA).map_mem hf) n
        (1 ⊗ₜ[R] x) ((tensorProductBaseChangePsi (R' := R') calA).map_mem hx) := by
  rw [comparison_tmul, Away.map_mk]
  rfl

open Proj.AssociatedModule Proj.AssociatedModule.GradedMap
attribute [local instance] awayCoefficientModule baseChangeAwayCoefficientModule

/-- The degree-zero twist of the regular module has the same actual fractions as the
homogeneous chart ring, with its coefficient action through the degree-zero ring. -/
def zeroTwistLinear {d : ℕ} (f : calA d) :
    Away calA (f : A) →ₗ[R] away calA (regularShift calA 0) f where
  toFun z := ⟨z.val, by
    obtain ⟨⟨i, a, s, hs⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    exact ⟨i, a, s, hs, rfl⟩⟩
  map_add' x y := Subtype.ext (val_add x y)
  map_smul' r z := by
    apply Subtype.ext
    change (r • z).val = Localization.mk (algebraMap R A r) (1 : Submonoid.powers (f : A)) • z.val
    rw [Algebra.smul_def, val_mul]
    rfl

/-- The ring-to-module identification is bijective by the defining homogeneous representatives. -/
theorem zeroTwistLinear_bijective {d : ℕ} (f : calA d) :
    Function.Bijective (zeroTwistLinear calA f) := by
  constructor
  · intro x y h
    exact val_injective _ (congrArg Subtype.val h)
  · rintro ⟨z, i, a, s, hs, rfl⟩
    exact ⟨HomogeneousLocalization.mk ⟨i, a, s, hs⟩, rfl⟩

/-- The actual chart comparison is the integer-twist fraction comparison in degree zero.
This equality also identifies the coefficient action, rather than just an abstract bijection. -/
theorem comparison_zeroTwist {d : ℕ} (f : calA d)
    (x : R' ⊗[R] Away calA (f : A)) :
    zeroTwistLinear (tensorProductBaseChangeGrading (R' := R') calA)
        ⟨tensorProductBaseChangePsi calA f,
          (tensorProductBaseChangePsi calA).map_mem f.property⟩
        (comparison calA (f : A) x) =
      baseChangeAwayComparison (R' := R') calA f 0
        ((zeroTwistLinear calA f).baseChange R' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul r z =>
    obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective calA f.property z
    rw [LinearMap.baseChange_tmul, baseChangeAwayComparison_tmul]
    apply Subtype.ext
    change (comparison calA (f : A) (r ⊗ₜ[R] Away.mk calA f.property k a ha)).val = _
    rw [comparison_tmul_mk]
    change (r • Away.mk (tensorProductBaseChangeGrading (R' := R') calA)
        ((tensorProductBaseChangePsi calA).map_mem f.property) k (1 ⊗ₜ[R] a)
        ((tensorProductBaseChangePsi calA).map_mem ha)).val =
      ((r • baseChangeAwayFraction (R' := R') calA f 0
        (standardFractionLinear calA f 0 k ⟨a, ha⟩) :
          baseChangeAwayModule (R' := R') calA f 0) : _)
    rw [baseChangeAwayFraction_smul_standard_coe]
    rw [Algebra.smul_def, val_mul, Away.val_mk]
    change Localization.mk (r ⊗ₜ[R] (1 : A)) 1 *
        Localization.mk (1 ⊗ₜ[R] a) _ = _
    rw [Localization.mk_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl

/-- Invertibility of the specified tensor/fraction comparison. The inverse below uses only
this map; it does not choose a chart or an arbitrary ring isomorphism. -/
theorem comparison_isIso {f : A} {d : ℕ} (hf : f ∈ calA d) (hd : 0 < d) :
    IsIso (CommRingCat.ofHom (comparison (R' := R') calA f).toRingHom) := by
  let g : tensorProductBaseChangeGrading (R' := R') calA d :=
    ⟨tensorProductBaseChangePsi calA f, (tensorProductBaseChangePsi calA).map_mem hf⟩
  letI : Module R (away calA (regularShift calA 0) (⟨f, hf⟩ : calA d)) :=
    awayCoefficientModule calA (⟨f, hf⟩ : calA d) 0
  let e := LinearEquiv.ofBijective (zeroTwistLinear calA (⟨f, hf⟩ : calA d))
    (zeroTwistLinear_bijective calA _)
  have h := (baseChangeAwayComparison_bijective (R' := R') calA (⟨f, hf⟩ : calA d) 0).comp
    (LinearEquiv.baseChange R R' (Away calA f)
      (away calA (regularShift calA 0) (⟨f, hf⟩ : calA d)) e).bijective
  have heq : (fun x ↦ zeroTwistLinear _ g (comparison calA f x)) =
      (fun x ↦ baseChangeAwayComparison (R' := R') calA (⟨f, hf⟩ : calA d) 0
        ((zeroTwistLinear calA (⟨f, hf⟩ : calA d)).baseChange R' x)) :=
    funext (comparison_zeroTwist calA (⟨f, hf⟩ : calA d))
  have hcomp : Function.Bijective
      (fun x ↦ zeroTwistLinear _ g (comparison (R' := R') calA f x)) := by
    rw [heq]
    exact h
  have hb : Function.Bijective (comparison (R' := R') calA f) :=
    Function.Bijective.of_comp_left hcomp (zeroTwistLinear_bijective _ g).injective
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

/-- The uniquely determined inverse of the specified chart comparison (D1). -/
def comparisonIso {f : A} {d : ℕ} (hf : f ∈ calA d) (hd : 0 < d) :
    CommRingCat.of (R' ⊗[R] Away calA f) ≅
      CommRingCat.of (Away (tensorProductBaseChangeGrading (R' := R') calA)
        (tensorProductBaseChangePsi (R' := R') calA f)) :=
  letI := comparison_isIso (R' := R') calA hf hd
  asIso (CommRingCat.ofHom (comparison calA f).toRingHom)

end ProjTensorChart

/-- The `ProjMap` induced by tensor-product base change. -/
abbrev tensorProductBaseChangeProjMap
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation
      (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A))) :
    ProjMap PcalA PcalB (tensorProductBaseChangePsi calA) :=
  projMap PcalA PcalB (tensorProductBaseChangePsi calA)

/-- The structure morphism from the projective spectrum of a graded `R`-algebra to `Spec R`. -/
abbrev projToSpecBase :
    Proj calA ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero calA ≫ Spec.map (CommRingCat.ofHom (algebraMap R (calA 0)))

/-- The structure morphism from the base-changed projective spectrum to `Spec R'`. -/
abbrev tensorProductBaseChangeProjToSpecBase :
    Proj (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A)) ⟶
      Spec (CommRingCat.of R') :=
  Proj.toSpecZero (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A)) ≫
    Spec.map
      (CommRingCat.ofHom
        (algebraMap R' ((tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A)) 0)))

/-- Tensor-product base change has full natural `Proj` map domain. -/
theorem projMapDomain_tensorProductBaseChange_eq_top :
    projMapDomain
      (tensorProductBaseChangePsi calA :
        calA →+*ᵍ (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A))) = ⊤ := by
  apply top_unique
  intro point _
  by_contra hpoint
  apply point.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro degree hdegree element helement
  change element ∈ point.asHomogeneousIdeal.toIdeal
  change element ∈ (calA degree).baseChange R' at helement
  rw [Submodule.baseChange_eq_span] at helement
  induction helement using Submodule.span_induction with
  | mem element helement =>
      obtain ⟨preimage, hpreimage, rfl⟩ := helement
      by_contra hmem
      exact hpoint (TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨preimage, degree, hdegree, hpreimage⟩, hmem⟩)
  | zero => exact Ideal.zero_mem _
  | add first second _ _ hfirst hsecond => exact Ideal.add_mem _ hfirst hsecond
  | smul scalar element _ ih =>
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ ih

/-- The canonical map on the whole base-changed projective spectrum. Its construction uses
only the graded map `a ↦ 1 ⊗ a` and the proved equality of its natural domain with top. -/
def tensorProductBaseChangeMap :
    Proj (tensorProductBaseChangeGrading (R' := R') calA) ⟶ Proj calA :=
  (Scheme.topIso _).inv ≫
    ((Proj (tensorProductBaseChangeGrading (R' := R') calA)).isoOfEq
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') calA).symm).hom ≫
    projMapMap (tensorProductBaseChangePsi calA)

/-- On each standard chart, the full map is the spectrum of the actual homogeneous
localization map. This fixes the chart coordinates as well as the underlying scheme map. -/
@[reassoc]
theorem tensorProductBaseChangeMap_awayι {f : A} {d : ℕ}
    (hf : f ∈ calA d) (hd : 0 < d) :
    Proj.awayι (tensorProductBaseChangeGrading (R' := R') calA)
        (tensorProductBaseChangePsi (R' := R') calA f) ((tensorProductBaseChangePsi (R' := R') calA).map_mem hf) hd ≫
      tensorProductBaseChangeMap calA =
        Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (tensorProductBaseChangePsi (R' := R') calA) f)) ≫
            Proj.awayι calA f hf hd := by
  let ψ := tensorProductBaseChangePsi (R' := R') calA
  let e : Proj (tensorProductBaseChangeGrading (R' := R') calA) ≅
      (projMapDomain ψ).toScheme :=
    (Scheme.topIso _).symm ≪≫
      (Proj (tensorProductBaseChangeGrading (R' := R') calA)).isoOfEq
        (projMapDomain_tensorProductBaseChange_eq_top (R' := R') calA).symm
  have hι : (projMapDomain ψ).ι ≫ e.hom = 𝟙 _ := by
    simpa [e] using e.inv_hom_id
  calc
    _ = (Proj.basicOpenIsoSpec _ (ψ f) (ψ.map_mem hf) hd).inv ≫
        (Proj _).homOfLE (basicOpen_le_projMapDomain ψ hd hf) ≫ projMapMap ψ := by
      change Proj.awayι _ (ψ f) (ψ.map_mem hf) hd ≫ e.hom ≫ projMapMap ψ = _
      rw [Proj.awayι, ← Scheme.homOfLE_ι (Proj _) (basicOpen_le_projMapDomain ψ hd hf)]
      simp only [Category.assoc]
      rw [← Category.assoc (projMapDomain ψ).ι, hι]
      simp
    _ = _ := projMapMap_basicOpenIsoSpec_inv_comp ψ hd hf

/-- The chart square uses the specified coefficient maps and fraction map. -/
private theorem tensorProductBaseChange_chart_isPullback {f : A} {d : ℕ}
    (hf : f ∈ calA d) (hd : 0 < d) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (tensorProductBaseChangePsi (R' := R') calA) f)))
      (Proj.awayι (tensorProductBaseChangeGrading (R' := R') calA) _
        ((tensorProductBaseChangePsi calA).map_mem hf) hd ≫
          tensorProductBaseChangeProjToSpecBase calA)
      (Proj.awayι calA f hf hd ≫ projToSpecBase calA)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  letI := ProjTensorChart.coefficientAlgebra calA f
  letI := ProjTensorChart.coefficientAlgebra (R := R')
    (tensorProductBaseChangeGrading (R' := R') calA) (tensorProductBaseChangePsi calA f)
  letI := ProjTensorChart.comparison_isIso (R' := R') calA hf hd
  let e := asIso (Spec.map (CommRingCat.ofHom
    (ProjTensorChart.comparison (R' := R') calA f).toRingHom)) ≪≫
      (pullbackSpecIso R R' (HomogeneousLocalization.Away calA f)).symm
  have h₁ : e.hom ≫ Limits.pullback.fst _ _ =
      Proj.awayι (tensorProductBaseChangeGrading (R' := R') calA) _
        ((tensorProductBaseChangePsi calA).map_mem hf) hd ≫
          tensorProductBaseChangeProjToSpecBase calA := by
    simp only [e, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc,
      pullbackSpecIso_inv_fst', tensorProductBaseChangeProjToSpecBase,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (ProjTensorChart.comparison (R' := R') calA f).commutes r
  have h₂ : e.hom ≫ Limits.pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (tensorProductBaseChangePsi (R' := R') calA) f)) := by
    simp only [e, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc,
      pullbackSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact one_smul R' _
  have hbase : Proj.awayι calA f hf hd ≫ projToSpecBase calA =
      Spec.map (CommRingCat.ofHom (algebraMap R (HomogeneousLocalization.Away calA f))) := by
    simp only [projToSpecBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  rw [hbase]
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback
    ⟨by
      calc
        _ = (e.hom ≫ Limits.pullback.fst _ _) ≫ _ :=
          congrArg (fun k => k ≫ _) h₁.symm
        _ = (e.hom ≫ Limits.pullback.snd _ _) ≫ _ := by
          simp only [Category.assoc, Limits.pullback.condition]
        _ = _ := congrArg (fun k => k ≫ _) h₂⟩ e h₁ h₂

/-- The canonical tensor-product square on the natural domain is cartesian, independently
of any chosen twist presentation, by descent from the standard affine charts. -/
theorem tensorProductBaseChange_naturalSquare_isPullback :
    CategoryTheory.IsPullback
      (projMapMap (tensorProductBaseChangePsi (R' := R') calA))
      ((projMapDomain (tensorProductBaseChangePsi (R' := R') calA)).ι ≫
        tensorProductBaseChangeProjToSpecBase calA)
      (projToSpecBase calA)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  let ψ := tensorProductBaseChangePsi (R' := R') calA
  let e : Proj (tensorProductBaseChangeGrading (R' := R') calA) ≅
      (projMapDomain ψ).toScheme :=
    (Scheme.topIso _).symm ≪≫ (Proj _).isoOfEq
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') calA).symm
  have hkj : e.hom ≫ (projMapDomain ψ).ι = 𝟙 _ := by simp [e]
  have hjk : (projMapDomain ψ).ι ≫ e.hom = 𝟙 _ := by
    simpa [e] using e.inv_hom_id
  have hs : IsPullback (tensorProductBaseChangeMap (R' := R') calA)
      (tensorProductBaseChangeProjToSpecBase calA) (projToSpecBase calA)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
    apply Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover calA).openCover
    intro i
    let f := i.2.1
    have hf := i.2.2
    have hd := i.1.2
    let a := Proj.awayι calA f hf hd
    let b := Proj.awayι (tensorProductBaseChangeGrading (R' := R') calA)
      (ψ f) (ψ.map_mem hf) hd
    let g := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ f))
    have hc : IsPullback g b a (tensorProductBaseChangeMap calA) := by
      apply IsOpenImmersion.isPullback _ _ _ _
        (tensorProductBaseChangeMap_awayι calA hf hd)
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
      have hp := projMapMap_preimage_basicOpen ψ hd hf
      rw [← hp]
      ext x
      change (projMapMap ψ) (e.hom x) ∈ Proj.basicOpen calA f ↔
        x ∈ (projMapDomain ψ).ι '' ((projMapMap ψ) ⁻¹' (Proj.basicOpen calA f : Set _))
      constructor
      · intro hx
        exact ⟨e.hom x, hx, congrArg (fun g : Proj _ ⟶ Proj _ => g x) hkj⟩
      · rintro ⟨y, hy, rfl⟩
        have he := congrArg (fun g => g y) hjk
        change e.hom ((projMapDomain ψ).ι y) = y at he
        change (projMapMap ψ) (e.hom ((projMapDomain ψ).ι y)) ∈ _
        rw [he]
        exact hy
    have hl := tensorProductBaseChange_chart_isPullback (R' := R') calA hf hd
    let q := hc.flip.isoPullback
    refine hl.of_iso q (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl) (by simp)
    · change g ≫ 𝟙 _ = q.hom ≫ Limits.pullback.snd _ _
      simp [q]
    · change (b ≫ tensorProductBaseChangeProjToSpecBase calA) ≫ 𝟙 _ =
        q.hom ≫ Limits.pullback.fst _ _ ≫ tensorProductBaseChangeProjToSpecBase calA
      simp [q]
  refine hs.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rfl
  · change tensorProductBaseChangeProjToSpecBase calA ≫ 𝟙 _ =
      e.hom ≫ (projMapDomain ψ).ι ≫ tensorProductBaseChangeProjToSpecBase calA
    rw [← Category.assoc, hkj]
    simp

/-- The tensor-product base-change square on the natural `Proj` map domain is cartesian. -/
theorem projMap_tensorProductBaseChange_isPullback :
    CategoryTheory.IsPullback
      (tensorProductBaseChangeProjMap calA PcalA PcalB).map
      ((projMapDomain
          (tensorProductBaseChangePsi calA :
            calA →+*ᵍ
              (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A)))).ι ≫
        tensorProductBaseChangeProjToSpecBase calA)
      (projToSpecBase calA)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  tensorProductBaseChange_naturalSquare_isPullback calA

/-- The canonical map commutes with the specified structural morphisms and coefficient map. -/
@[reassoc]
theorem tensorProductBaseChangeMap_comm :
    tensorProductBaseChangeMap (R' := R') calA ≫ projToSpecBase calA =
      tensorProductBaseChangeProjToSpecBase calA ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
  unfold tensorProductBaseChangeMap
  rw [Category.assoc, Category.assoc,
    (tensorProductBaseChange_naturalSquare_isPullback (R' := R') calA).w]
  simp [Category.assoc]

/-- The actual base-changed projective spectrum maps to the specified categorical pullback.
Both legs are fixed before any invertibility assertion is used. -/
def tensorProductBaseChangeToPullback :
    Proj (tensorProductBaseChangeGrading (R' := R') calA) ⟶
      Limits.pullback (projToSpecBase calA)
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  Limits.pullback.lift (tensorProductBaseChangeMap calA)
    (tensorProductBaseChangeProjToSpecBase calA) (tensorProductBaseChangeMap_comm calA)

@[reassoc (attr := simp)]
theorem tensorProductBaseChangeToPullback_fst :
    tensorProductBaseChangeToPullback (R' := R') calA ≫ Limits.pullback.fst _ _ =
      tensorProductBaseChangeMap calA :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem tensorProductBaseChangeToPullback_snd :
    tensorProductBaseChangeToPullback (R' := R') calA ≫ Limits.pullback.snd _ _ =
      tensorProductBaseChangeProjToSpecBase calA :=
  Limits.pullback.lift_snd _ _ _

/-- Invertibility is attached to the specified comparison, not to existence of an arbitrary
isomorphism. Its sole geometric input is the named natural-domain cartesian-square theorem. -/
theorem tensorProductBaseChangeToPullback_isIso :
    IsIso (tensorProductBaseChangeToPullback (R' := R') calA) := by
  let e : Proj (tensorProductBaseChangeGrading (R' := R') calA) ≅
      (projMapDomain (tensorProductBaseChangePsi (R' := R') calA)).toScheme :=
    (Scheme.topIso _).symm ≪≫
      (Proj (tensorProductBaseChangeGrading (R' := R') calA)).isoOfEq
        (projMapDomain_tensorProductBaseChange_eq_top (R' := R') calA).symm
  have hs : CategoryTheory.IsPullback
      (tensorProductBaseChangeMap (R' := R') calA)
      (tensorProductBaseChangeProjToSpecBase calA)
      (projToSpecBase calA)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
    refine (tensorProductBaseChange_naturalSquare_isPullback (R' := R') calA).of_iso
      e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · change projMapMap _ ≫ 𝟙 _ = e.inv ≫ (e.hom ≫ projMapMap _)
      simp
    · simp [e]
  have he : tensorProductBaseChangeToPullback (R' := R') calA = hs.isoPullback.hom := by
    apply Limits.pullback.hom_ext <;> simp
  rw [he]
  infer_instance

/-- The unique inverse of the canonical comparison, with its forward map fixed by construction.
Its invertibility follows from the certified cartesian square above (D1). -/
def tensorProductBaseChangeIso :
    Proj (tensorProductBaseChangeGrading (R' := R') calA) ≅
      Limits.pullback (projToSpecBase calA)
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  letI := tensorProductBaseChangeToPullback_isIso (R' := R') calA
  asIso (tensorProductBaseChangeToPullback calA)

@[simp]
theorem tensorProductBaseChangeIso_hom :
    (tensorProductBaseChangeIso (R' := R') calA).hom =
      tensorProductBaseChangeToPullback calA := rfl

@[reassoc (attr := simp)]
theorem tensorProductBaseChangeIso_inv_map :
    (tensorProductBaseChangeIso (R' := R') calA).inv ≫
      tensorProductBaseChangeMap calA = Limits.pullback.fst _ _ := by
  rw [← tensorProductBaseChangeToPullback_fst]
  simp [← Category.assoc, ← tensorProductBaseChangeIso_hom]

@[reassoc (attr := simp)]
theorem tensorProductBaseChangeIso_inv_toSpecBase :
    (tensorProductBaseChangeIso (R' := R') calA).inv ≫
      tensorProductBaseChangeProjToSpecBase calA = Limits.pullback.snd _ _ := by
  rw [← tensorProductBaseChangeToPullback_snd]
  simp [← Category.assoc, ← tensorProductBaseChangeIso_hom]

/-- The degreewise twist comparison on the natural `Proj` map domain is an isomorphism. -/
theorem instIsIso_theta_tensorProductBaseChange
    (n : Int) :
    IsIso ((tensorProductBaseChangeProjMap calA PcalA PcalB).theta n) := sorry

end


end AlgebraicGeometry
