module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.SquareZeroExtension
public import ReasLib.Algebra.Homology.DerivedCategory.NilpotentLift
public import ReasLib.Algebra.Category.ModuleCat.Tor.Pairing
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatTensorComparison
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Quotient
public import ReasLib.Algebra.Category.ModuleCat.FlatLift.BaseChange

/-!
# The ordinary Ext obstruction for relative flat module lifts

The ordinary obstruction is the image of the existing curvature class under the
specified derived-to-ordinary tensor augmentation. No lift, inverse, or coefficient
object is selected from an existence theorem. The relative-flat comparison concerns
this particular augmentation, rather than an unspecified isomorphism of its endpoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped DerivedTensorProduct TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

namespace ModuleCat.SquareZeroExtension

variable {R' R : Type u} [CommRing R'] [CommRing R]

/-- The degree-zero derived module has the explicit upper bound zero. -/
theorem single0_isBoundedAbove (M : ModuleCat.{u} R) :
    (CategoryTheory.ModuleCat.single0 M).IsBoundedAbove :=
  ⟨0, inferInstance⟩

/-- The specified augmentation from the derived coefficient to the ordinary `M ⊗ I`.
It is defined for every module; its invertibility requires additional hypotheses. -/
def ordinaryCoefficientComparison (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) :
    (CategoryTheory.ModuleCat.single0 M ⊗[R]^L kernelSingle f) ⟶
      CategoryTheory.ModuleCat.single0 (M ⊗ kernelModule f) :=
  (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (CategoryTheory.ModuleCat.single0 M) (kernelSingle f)).hom ≫
      CategoryTheory.ModuleCat.Tor.Pairing.singleTensorComparison M (kernelModule f)

/-- The same specified coefficient comparison after the obstruction's shift by two. -/
def ordinaryCoefficientShiftComparison (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) :
    tensorKernelShift f (CategoryTheory.ModuleCat.single0 M) ⟶
      (CategoryTheory.ModuleCat.single0 (M ⊗ kernelModule f))⟦(2 : ℤ)⟧ :=
  (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
    (ordinaryCoefficientComparison f M)

/-- The ordinary degree-two obstruction, using mathlib's canonical Ext/Hom equivalence. -/
def canonicalExtClass (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) :
    Abelian.Ext M (M ⊗ kernelModule f) 2 :=
  Abelian.Ext.homEquiv.symm
    (canonicalClass f (CategoryTheory.ModuleCat.single0 M) (single0_isBoundedAbove M) ≫
      ordinaryCoefficientShiftComparison f M)

/-- The defining formula exposes precisely which image of the curvature class is used. -/
@[simp] theorem canonicalExtClass_hom (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) :
    (canonicalExtClass f M).hom =
      canonicalClass f (CategoryTheory.ModuleCat.single0 M) (single0_isBoundedAbove M) ≫
        ordinaryCoefficientShiftComparison f M :=
  Abelian.Ext.homEquiv.apply_symm_apply _

/-- The NilpotentLift predicate uses exactly the strict projective lift predicate above. -/
theorem existsBoundedAboveProjectiveLift_single0_iff
    [Algebra R' R] (M : ModuleCat.{u} R) :
    existsBoundedAboveProjectiveLift (algebraMap R' R)
        (CategoryTheory.ModuleCat.single0 M) ↔
      CategoryTheory.ModuleCat.NilpotentLift.existsBoundedAboveDerivedLift R' M :=
  Iff.rfl

/-- If the specified coefficient augmentation is invertible, the ordinary Ext class
vanishes exactly when the derived curvature class vanishes. -/
theorem canonicalExtClass_eq_zero_iff (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) (h : IsIso (ordinaryCoefficientComparison f M)) :
    canonicalExtClass f M = 0 ↔
      canonicalClass f (CategoryTheory.ModuleCat.single0 M) (single0_isBoundedAbove M) = 0 := by
  letI := h
  haveI : IsIso (ordinaryCoefficientShiftComparison f M) := by
    dsimp [ordinaryCoefficientShiftComparison]
    infer_instance
  constructor
  · intro hω
    have hh := congrArg Abelian.Ext.hom hω
    rw [canonicalExtClass_hom, Abelian.Ext.zero_hom] at hh
    exact (cancel_mono (ordinaryCoefficientShiftComparison f M)).mp (by simpa using hh)
  · intro hω
    apply Abelian.Ext.ext
    simp [canonicalExtClass_hom, hω]

/-- The ordinary obstruction has the strict bounded projective lift criterion whenever
its specified coefficient comparison is invertible. -/
theorem canonicalExtClass_eq_zero_iff_existsBoundedAboveProjectiveLift
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (M : ModuleCat.{u} R) (h : IsIso (ordinaryCoefficientComparison f M)) :
    canonicalExtClass f M = 0 ↔
      existsBoundedAboveProjectiveLift f (CategoryTheory.ModuleCat.single0 M) :=
  (canonicalExtClass_eq_zero_iff f M h).trans
    (canonicalClass_eq_zero_iff_existsBoundedAboveProjectiveLift f _ (single0_isBoundedAbove M))

/-- The structural map of a tensor pushout of a square-zero quotient is square-zero.
The standard tensor-kernel formula is applied with the native algebra actions. -/
theorem tensorAlgebraMap_isSquareZero
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [(algebraMap A' A).IsSquareZeroExtension] :
    (algebraMap P' (P' ⊗[A'] A)).IsSquareZeroExtension := by
  constructor
  · exact Algebra.TensorProduct.includeLeft_surjective A' P'
      (RingHom.IsSquareZeroExtension.surjective (f := algebraMap A' A))
  · have hker : RingHom.ker (algebraMap P' (P' ⊗[A'] A)) =
        (RingHom.ker (algebraMap A' A)).map (algebraMap A' P') := by
      have h := LinearMap.ker_tensorProductMk_of_surjective
        (R := A') (K := A) (M := P')
        (RingHom.IsSquareZeroExtension.surjective (f := algebraMap A' A))
      rw [Ideal.smul_top_eq_map] at h
      ext x
      change x ⊗ₜ[A'] (1 : A) = 0 ↔ x ∈ (RingHom.ker (algebraMap A' A)).map
        (algebraMap A' P')
      have hx : x ⊗ₜ[A'] (1 : A) = 0 ↔ (1 : A) ⊗ₜ[A'] x = 0 := by
        constructor
        · intro hx
          simpa using congrArg (TensorProduct.comm A' P' A) hx
        · intro hx
          simpa using congrArg (TensorProduct.comm A' A P') hx
      rw [hx]
      change x ∈ LinearMap.ker (TensorProduct.mk A' A P' (1 : A)) ↔ _
      rw [h]
      rfl
    rw [hker, ← Ideal.map_pow,
      RingHom.IsSquareZeroExtension.ker_sq_eq_bot (f := algebraMap A' A), Ideal.map_bot]

/-- In a relative flat square-zero situation the *specified* augmentation is invertible.
Flatness is over `A`, not over the larger coefficient ring `P' ⊗[A'] A`.
This is the resolution argument in Stacks 0DZ2, including its footnote. -/
theorem ordinaryCoefficientComparison_isIso_of_relativeFlat
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [Module.Flat A' P']
    [(algebraMap A' A).IsSquareZeroExtension]
    (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M)) :
    letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
    IsIso (ordinaryCoefficientComparison (algebraMap P' (P' ⊗[A'] A)) M) := sorry

/-- A strict bounded projective lift annihilates the ordinary obstruction even
without invertibility of the coefficient augmentation. -/
theorem canonicalExtClass_eq_zero_of_existsBoundedAboveProjectiveLift
    (f : R' →+* R) [f.IsSquareZeroExtension] (M : ModuleCat.{u} R)
    (hlift : existsBoundedAboveProjectiveLift f (CategoryTheory.ModuleCat.single0 M)) :
    canonicalExtClass f M = 0 := by
  have hω := (canonicalClass_eq_zero_iff_existsBoundedAboveProjectiveLift f _
    (single0_isBoundedAbove M)).mpr hlift
  apply Abelian.Ext.ext
  simp [canonicalExtClass_hom, hω]

/-- The relative flat lift criterion uses the ordinary Ext class with its actual
kernel coefficients, and the bounded projective criterion, at each intermediate step. -/
theorem canonicalExtClass_eq_zero_iff_existsFlatLift
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [Module.Flat A' P']
    [(algebraMap A' A).IsSquareZeroExtension]
    (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M)) :
    letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
    canonicalExtClass (algebraMap P' (P' ⊗[A'] A)) M = 0 ↔
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' P' M := by
  letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
  have hc := ordinaryCoefficientComparison_isIso_of_relativeFlat M hMflat
  exact ((canonicalExtClass_eq_zero_iff_existsBoundedAboveProjectiveLift _ M hc).trans
    (existsBoundedAboveProjectiveLift_single0_iff M)).trans
      (CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_iff_existsBoundedAboveDerivedLift
        (RingHom.IsSquareZeroExtension.surjective (f := algebraMap A' A))
        (RingHom.IsSquareZeroExtension.ker_isNilpotent (algebraMap A' A)) M hMflat).symm

/-- Flatness of the source base change gives flatness of the induced target map. -/
theorem tensorCodomainIncludeRight_flat (f : R' →+* R)
    {S' : Type u} [CommRing S'] (g : R' →+* S') (hg : g.Flat) :
    (tensorCodomainIncludeRight f g).Flat := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  exact RingHom.Flat.isStableUnderBaseChange R' S' R (S' ⊗[R'] R) hg

/-- The flat base-change map on the ordinary obstruction uses the actual tensor/kernel
comparison; hence it compares a single specified Ext class across the square. -/
theorem canonicalExtClass_baseChange (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (hflat : (tensorCodomainIncludeRight f g).Flat) (M : ModuleCat.{u} R) :
    canonicalExtClass (tensorCodomainRingHom f g)
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) =
      (CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
        (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f) hflat 2
        (canonicalExtClass f M)).comp
          (Abelian.Ext.mk₀ (kernelTensorBaseChange f g M)) (add_zero 2) := sorry

/-- Local disappearance refers to the image of the original ordinary Ext obstruction,
not a separately chosen class with localized coefficients. -/
theorem canonicalExtClass_baseChange_eq_zero_iff
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (hflat : (tensorCodomainIncludeRight f g).Flat) (M : ModuleCat.{u} R) :
    (CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
        (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f) hflat 2
        (canonicalExtClass f M)).comp
          (Abelian.Ext.mk₀ (kernelTensorBaseChange f g M)) (add_zero 2) = 0 ↔
      canonicalExtClass (tensorCodomainRingHom f g)
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) = 0 := by
  rw [canonicalExtClass_baseChange f g hflat M]

/-- The image of the original class vanishes if the base-changed module admits
a strict bounded projective lift. No independent local obstruction is chosen. -/
theorem canonicalExtClass_baseChange_image_eq_zero_of_lift
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (hflat : (tensorCodomainIncludeRight f g).Flat) (M : ModuleCat.{u} R)
    (hlift : existsBoundedAboveProjectiveLift (tensorCodomainRingHom f g)
      (CategoryTheory.ModuleCat.single0
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M))) :
    (CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
        (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f) hflat 2
        (canonicalExtClass f M)).comp
          (Abelian.Ext.mk₀ (kernelTensorBaseChange f g M)) (add_zero 2) = 0 := by
  rw [← canonicalExtClass_baseChange f g hflat M]
  exact canonicalExtClass_eq_zero_of_existsBoundedAboveProjectiveLift _ _ hlift

/-- Principal localization is the flat base-change formula for the same Ext class.
The target is the canonical tensor pushout, so no ring isomorphism is chosen. -/
theorem canonicalExtClass_away (f : R' →+* R) [f.IsSquareZeroExtension]
    (r : R') (M : ModuleCat.{u} R) :
    let g := algebraMap R' (Localization.Away r)
    let hflat := tensorCodomainIncludeRight_flat f g
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r)))
    canonicalExtClass (tensorCodomainRingHom f g)
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) =
      (CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
        (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f) hflat 2
        (canonicalExtClass f M)).comp
          (Abelian.Ext.mk₀ (kernelTensorBaseChange f g M)) (add_zero 2) := by
  dsimp only
  exact canonicalExtClass_baseChange f _ _ M

set_option backward.isDefEq.respectTransparency false in
/-- The localization universal property identifies the actual principal localization
with the tensor pushout. The equivalence is over the original target ring. -/
def awayTensorCodomainEquiv (f : R' →+* R) (r : R') :
    Localization.Away (f r) ≃ₐ[R]
      tensorCodomain f (algebraMap R' (Localization.Away r)) := by
  letI := f.toAlgebra
  have halg : (algebraMap R' (Localization.Away r)).toAlgebra =
      (inferInstance : Algebra R' (Localization.Away r)) := toAlgebra_algebraMap
  have hloc : IsLocalization.Away (f r)
      (tensorCodomain f (algebraMap R' (Localization.Away r))) := by
    dsimp only [tensorCodomain, instCommRing_tensorCodomain,
      instAlgebra_tensorCodomain, tensorCodomainIncludeRight]
    rw [halg]
    exact IsLocalization.Away.tensorRight (R := R') (A := Localization.Away r)
      (S := R) (r := r)
  letI := hloc
  exact IsLocalization.algEquiv (Submonoid.powers (f r)) _ _

/-- The equivalence preserves the structural map from the original target. -/
@[simp] theorem awayTensorCodomainEquiv_algebraMap (f : R' →+* R) (r : R') (x : R) :
    awayTensorCodomainEquiv f r (algebraMap R (Localization.Away (f r)) x) =
      tensorCodomainIncludeRight f (algebraMap R' (Localization.Away r)) x :=
  (awayTensorCodomainEquiv f r).commutes x

/-- It also preserves the map from the localized source, so the two quotient
presentations describe the same lifting problem. -/
theorem awayTensorCodomainEquiv_comp_awayMap (f : R' →+* R) (r : R') :
    (awayTensorCodomainEquiv f r).toRingHom.comp (Localization.awayMap f r) =
      tensorCodomainRingHom f (algebraMap R' (Localization.Away r)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  ext x
  change awayTensorCodomainEquiv f r
    (Localization.awayMap f r (algebraMap R' (Localization.Away r) x)) = _
  rw [show Localization.awayMap f r (algebraMap R' (Localization.Away r) x) =
    algebraMap R (Localization.Away (f r)) (f x) from IsLocalization.map_eq _ _]
  exact (awayTensorCodomainEquiv_algebraMap f r (f x)).trans
    (tensorCodomain_commutes f (algebraMap R' (Localization.Away r)) x).symm

/-- The actual localized module, extended along the specified ring equivalence,
is the module over the tensor pushout used by obstruction base change. -/
def awayBaseChangeModuleIso (f : R' →+* R) (r : R') (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (awayTensorCodomainEquiv f r).toRingHom).obj
      ((ModuleCat.extendScalars (algebraMap R (Localization.Away (f r)))).obj M) ≅
    (ModuleCat.extendScalars
      (tensorCodomainIncludeRight f (algebraMap R' (Localization.Away r)))).obj M :=
  ((ModuleCat.extendScalarsComp (algebraMap R (Localization.Away (f r)))
    (awayTensorCodomainEquiv f r).toRingHom).app M).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj M)
        (RingHom.ext (awayTensorCodomainEquiv_algebraMap f r)))

/-- The same transport on a prospective lift respects the localized quotient map. -/
def awayLiftModuleIso (f : R' →+* R) (r : R')
    (N : ModuleCat.{u} (Localization.Away r)) :
    (ModuleCat.extendScalars
      (tensorCodomainRingHom f (algebraMap R' (Localization.Away r)))).obj N ≅
    (ModuleCat.extendScalars (awayTensorCodomainEquiv f r).toRingHom).obj
      ((ModuleCat.extendScalars (Localization.awayMap f r)).obj N) :=
  eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj N)
      (awayTensorCodomainEquiv_comp_awayMap f r).symm) ≪≫
    (ModuleCat.extendScalarsComp (Localization.awayMap f r)
      (awayTensorCodomainEquiv f r).toRingHom).app N

/-- An actual relative flat lift on the principal open gives a lift of the
specified tensor-pushout module. The witness and its relative flatness are retained. -/
theorem existsFlatLift_away_to_tensor
    {A' : Type u} [CommRing A'] [Algebra R' R] [Algebra A' R']
    (r : R') (M : ModuleCat.{u} R)
    (hlift : CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away A' R' r M) :
    let f := algebraMap R' R
    let g := algebraMap R' (Localization.Away r)
    letI := (tensorCodomainRingHom f g).toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' (Localization.Away r)
      ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) := by
  dsimp only
  obtain ⟨N, hN, ⟨e⟩⟩ := hlift
  refine ⟨N, hN, ⟨?_⟩⟩
  exact awayLiftModuleIso (algebraMap R' R) r N ≪≫
    (ModuleCat.extendScalars (awayTensorCodomainEquiv (algebraMap R' R) r).toRingHom).mapIso e ≪≫
      awayBaseChangeModuleIso (algebraMap R' R) r M

/-- The actual principal-open lifting predicate and its specified tensor-pushout
presentation are equivalent. Reflection uses scalar extension along the same
ring equivalence, not an arbitrary isomorphism of coefficient objects. -/
theorem existsFlatLift_away_iff_tensor
    {A' : Type u} [CommRing A'] [Algebra R' R] [Algebra A' R']
    (r : R') (M : ModuleCat.{u} R) :
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away A' R' r M ↔
      let f := algebraMap R' R
      let g := algebraMap R' (Localization.Away r)
      letI := (tensorCodomainRingHom f g).toAlgebra
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' (Localization.Away r)
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) := by
  constructor
  · exact existsFlatLift_away_to_tensor r M
  · dsimp only
    rintro ⟨N, hN, ⟨i⟩⟩
    let e := awayTensorCodomainEquiv (algebraMap R' R) r
    let E := ModuleCat.extendScalars e.toRingHom
    letI : E.IsEquivalence :=
      (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
    refine ⟨N, hN, ⟨?_⟩⟩
    exact E.preimageIso ((awayLiftModuleIso (algebraMap R' R) r N).symm ≪≫ i ≪≫
      (awayBaseChangeModuleIso (algebraMap R' R) r M).symm)

/-- Source flatness cancels the specified kernel comparison on Ext². In particular,
vanishing of the composite is used only after proving that comparison invertible. -/
theorem canonicalExtClass_baseChange_map_eq_zero_iff_of_flat
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (hg : g.Flat)
    (M : ModuleCat.{u} R) :
    CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
        (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f)
        (tensorCodomainIncludeRight_flat f g hg) 2 (canonicalExtClass f M) = 0 ↔
      canonicalExtClass (tensorCodomainRingHom f g)
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) = 0 := by
  letI := kernelTensorBaseChange_isIso_of_flat f g hg M
  rw [canonicalExtClass_baseChange f g (tensorCodomainIncludeRight_flat f g hg) M]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    have h' := congrArg (fun x => x.comp
      (Abelian.Ext.mk₀ (inv (kernelTensorBaseChange f g M))) (add_zero 2)) h
    simpa only [Abelian.Ext.comp_assoc_of_second_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
      Abelian.Ext.comp_mk₀_id, Abelian.Ext.zero_comp] using h'

/-- The finite-source Ext² detector applied to the original ordinary obstruction.
The hypotheses concern the unpostcomposed flat-base-change images of that class. -/
theorem canonicalExtClass_eq_zero_of_localizations_of_finite
    (f : R' →+* R) [f.IsSquareZeroExtension]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    {S : Type u} [CommRing S] [Algebra R S]
    (J : Ideal R) (hJ : J.FG) (hf : (algebraMap R S).Flat)
    (hquot : Function.Bijective ((algebraMap R S).quotientByIdeal J))
    (hloc : ∀ r ∈ J, CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
      (algebraMap R (Localization.Away r)) M (M ⊗ kernelModule f)
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r)))
      2 (canonicalExtClass f M) = 0)
    (hS : CategoryTheory.ModuleCat.Ext.FlatBaseChange.map (algebraMap R S)
      M (M ⊗ kernelModule f) hf 2 (canonicalExtClass f M) = 0) :
    canonicalExtClass f M = 0 := by
  exact CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extTwoElement_eq_zero_of_localizations_of_finite
    M (M ⊗ kernelModule f) J hJ hf hquot (canonicalExtClass f M) hloc hS


section RelativeAway

variable {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
  [Algebra A' A] [Algebra A' P']

/-- Cancellation with explicitly recorded equal scalar actions. The equality proofs
only transport the presentation of the tensor product. -/
def awayCancelRingEquivAux (r : P')
    (α : Algebra P' (Localization.Away r)) (β : Algebra P' (P' ⊗[A'] A))
    (hα : α = (OreLocalization.instAlgebra : Algebra P' (Localization.Away r)))
    (hβ : β = (Algebra.TensorProduct.leftAlgebra : Algebra P' (P' ⊗[A'] A))) :
    letI := α
    letI := β
    (@TensorProduct P' _ (Localization.Away r) (P' ⊗[A'] A) _ _
      α.toModule β.toModule) ≃+*
      Localization.Away r ⊗[A'] A := by
  subst α β
  exact (Algebra.TensorProduct.cancelBaseChange A' P' (Localization.Away r)
    (Localization.Away r) A).toRingEquiv

/-- The transported cancellation still has the usual pure-tensor formula. -/
theorem awayCancelRingEquivAux_tmul (r : P')
    (α : Algebra P' (Localization.Away r)) (β : Algebra P' (P' ⊗[A'] A))
    (hα : α = (OreLocalization.instAlgebra : Algebra P' (Localization.Away r)))
    (hβ : β = (Algebra.TensorProduct.leftAlgebra : Algebra P' (P' ⊗[A'] A)))
    (s : Localization.Away r) (p : P') (a : A) :
    letI := α
    letI := β
    awayCancelRingEquivAux r α β hα hβ
      (@TensorProduct.tmul P' _ (Localization.Away r) (P' ⊗[A'] A) _ _
        α.toModule β.toModule s (p ⊗ₜ[A'] a)) =
      ((algebraMap P' (Localization.Away r)) p * s) ⊗ₜ[A'] a := by
  subst α β
  simp [awayCancelRingEquivAux, Algebra.smul_def]

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation of the original base change, with its specified tensor formula. -/
def awayCancelEquiv (r : P') :
    letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' (Localization.Away r))).toAlgebra
    tensorCodomain (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' (Localization.Away r)) ≃ₐ[Localization.Away r]
        Localization.Away r ⊗[A'] A := by
  letI := (algebraMap P' (Localization.Away r)).toAlgebra
  letI := (algebraMap P' (P' ⊗[A'] A)).toAlgebra
  let e := awayCancelRingEquivAux (A' := A') (A := A) r
    (algebraMap P' (Localization.Away r)).toAlgebra
    (algebraMap P' (P' ⊗[A'] A)).toAlgebra
    (@toAlgebra_algebraMap P' (Localization.Away r) _ _ OreLocalization.instAlgebra)
    (@toAlgebra_algebraMap P' (P' ⊗[A'] A) _ _ Algebra.TensorProduct.leftAlgebra)
  letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' (Localization.Away r))).toAlgebra
  letI : Module P' (P' ⊗[A'] A) := (algebraMap P' (P' ⊗[A'] A)).toAlgebra.toModule
  letI : Module P' (Localization.Away r) := (algebraMap P' (Localization.Away r)).toAlgebra.toModule
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro x
  change e (x ⊗ₜ[P'] (1 ⊗ₜ[A'] (1 : A))) = _
  simp [e, awayCancelRingEquivAux_tmul]

/-- Cancellation preserves the quotient map from the localized source. -/
theorem awayCancelEquiv_comp_left (r : P') :
    (awayCancelEquiv (A' := A') (A := A) r).toRingHom.comp
      (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
        (algebraMap P' (Localization.Away r))) =
      algebraMap (Localization.Away r) (Localization.Away r ⊗[A'] A) := by
  letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' (Localization.Away r))).toAlgebra
  ext x
  exact (awayCancelEquiv (A' := A') (A := A) r).commutes x

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation preserves the other side of the pushout square as well. -/
theorem awayCancelEquiv_comp_right (r : P') :
    (awayCancelEquiv (A' := A') (A := A) r).toRingHom.comp
      (tensorCodomainIncludeRight (algebraMap P' (P' ⊗[A'] A))
        (algebraMap P' (Localization.Away r))) =
      (Algebra.TensorProduct.map (Algebra.ofId P' (Localization.Away r))
        (AlgHom.id A' A)).toRingHom := by
  ext x <;> simp +instances [awayCancelEquiv, tensorCodomainIncludeRight,
    awayCancelRingEquivAux_tmul, Algebra.smul_def]
  all_goals rfl

/-- Scalar extension along cancellation transports the actual relative lift predicate. -/
theorem existsFlatLift_awayCancel_iff (r : P')
    (N : ModuleCat.{u} (tensorCodomain (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' (Localization.Away r)))) :
    letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' (Localization.Away r))).toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' (Localization.Away r) N ↔
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' (Localization.Away r)
        ((ModuleCat.extendScalars
          (awayCancelEquiv (A' := A') (A := A) r).toRingHom).obj N) := by
  let e := awayCancelEquiv (A' := A') (A := A) r
  let φ := tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' (Localization.Away r))
  let E := ModuleCat.extendScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  have cmp (L : ModuleCat.{u} (Localization.Away r)) :
      E.obj ((ModuleCat.extendScalars φ).obj L) ≅
        (ModuleCat.extendScalars
          (algebraMap (Localization.Away r) (Localization.Away r ⊗[A'] A))).obj L :=
    ((ModuleCat.extendScalarsComp φ e.toRingHom).app L).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj L)
        (awayCancelEquiv_comp_left r))
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨(cmp L).symm ≪≫ E.mapIso i⟩⟩
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨E.preimageIso (cmp L ≪≫ i)⟩⟩

/-- Flat scalar extension preserves flatness over a smaller base ring. -/
theorem relativeFlat_tensor {A P Q M : Type u} [CommRing A] [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra A Q] [Algebra P Q] [IsScalarTower A P Q]
    [AddCommGroup M] [Module A M] [Module P M] [IsScalarTower A P M]
    [Module.Flat A M] [Module.Flat P Q] : Module.Flat A (Q ⊗[P] M) := by
  apply Module.Flat.iff_lTensor_injectiveₛ.mpr
  intro V _ _ I
  let eI := TensorProduct.AlgebraTensorModule.assoc A P P Q M I
  let eV := TensorProduct.AlgebraTensorModule.assoc A P P Q M V
  let k := TensorProduct.AlgebraTensorModule.lTensor P M I.subtype
  have hk : Function.Injective k :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
  have ht : Function.Injective (k.lTensor Q) :=
    Module.Flat.lTensor_preserves_injective_linearMap k hk
  have hcomm : (eV.toLinearMap.restrictScalars A).comp (I.subtype.lTensor (Q ⊗[P] M)) =
      ((k.lTensor Q).restrictScalars A).comp (eI.toLinearMap.restrictScalars A) := by
    ext q i
    induction q using TensorProduct.induction_on with
    | zero => simp
    | tmul q m => rfl
    | add x y hx hy => simp_all
  intro x y hxy
  apply eI.injective
  apply ht
  change (((k.lTensor Q).restrictScalars A).comp (eI.toLinearMap.restrictScalars A)) x = (((k.lTensor Q).restrictScalars A).comp (eI.toLinearMap.restrictScalars A)) y
  rw [← hcomm]
  exact congrArg eV hxy

set_option backward.isDefEq.respectTransparency false in
theorem relativeFlat_extendScalars {A P Q : Type u} [CommRing A] [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra A Q] [Algebra P Q] [IsScalarTower A P Q]
    (M : ModuleCat.{u} P)
    (hM : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P)).obj M))
    [Module.Flat P Q] : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A Q)).obj
      ((ModuleCat.extendScalars (algebraMap P Q)).obj M)) := by
  let M₀ := (ModuleCat.restrictScalars (algebraMap A P)).obj M
  letI : IsScalarTower A P M₀ :=
    IsScalarTower.of_algebraMap_smul (fun a m => rfl)
  letI := hM
  let lQ : ((ModuleCat.restrictScalars (algebraMap P Q)).obj
      (ModuleCat.of Q Q)) ≃ₗ[P] Q :=
    { AddEquiv.refl Q with
      map_smul' := by
        intro p q
        change (algebraMap P Q p) * (show Q from q) = p • (show Q from q)
        exact (Algebra.smul_def p (show Q from q)).symm }
  let l := TensorProduct.congr lQ (LinearEquiv.refl P M)
  let e : ((ModuleCat.restrictScalars (algebraMap A Q)).obj
      ((ModuleCat.extendScalars (algebraMap P Q)).obj M)) ≃ₗ[A] (Q ⊗[P] M₀) :=
    { l.toAddEquiv with
      map_smul' := by
        intro a x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q m =>
          change ((algebraMap A Q a) * (show Q from q)) ⊗ₜ[P] m =
            (a • (show Q from q)) ⊗ₜ[P] m
          rw [Algebra.smul_def]
        | add x y hx hy =>
          have hl (u v) : l.toAddEquiv.toFun (u + v) =
              l.toAddEquiv.toFun u + l.toAddEquiv.toFun v :=
            l.toAddEquiv.map_add u v
          rw [smul_add, hl, hl, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  letI : Module.Flat A (Q ⊗[P] M₀) := relativeFlat_tensor
  exact Module.Flat.of_linearEquiv e

/-- Relative flatness survives principal localization and the specified cancellation.
Only flatness over `A` is assumed. -/
theorem awayBaseChange_relativeFlat [Module.Flat A' P']
    (r : P') (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M)) :
    Module.Flat A ((ModuleCat.restrictScalars
      (algebraMap A (Localization.Away r ⊗[A'] A))).obj
      ((ModuleCat.extendScalars (awayCancelEquiv (A' := A') (A := A) r).toRingHom).obj
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight
          (algebraMap P' (P' ⊗[A'] A))
          (algebraMap P' (Localization.Away r)))).obj M))) := by
  let f := algebraMap P' (P' ⊗[A'] A)
  let g := algebraMap P' (Localization.Away r)
  letI := (tensorCodomainRingHom f g).toAlgebra
  let e := awayCancelEquiv (A' := A') (A := A) r
  let k : (P' ⊗[A'] A) →ₐ[A] (Localization.Away r ⊗[A'] A) :=
    { (Algebra.TensorProduct.map (Algebra.ofId P' (Localization.Away r))
        (AlgHom.id A' A)).toRingHom with
      commutes' := by
        intro a
        change (Algebra.TensorProduct.map (Algebra.ofId P' (Localization.Away r))
          (AlgHom.id A' A)) (1 ⊗ₜ[A'] a) = 1 ⊗ₜ[A'] a
        simp }
  have hk : k.toRingHom = e.toRingHom.comp (tensorCodomainIncludeRight f g) :=
    (awayCancelEquiv_comp_right r).symm
  letI := k.toRingHom.toAlgebra
  letI : IsScalarTower A (P' ⊗[A'] A) (Localization.Away r ⊗[A'] A) :=
    IsScalarTower.of_algebraMap_eq (fun a => (k.commutes a).symm)
  have hkflat : k.toRingHom.Flat := by
    rw [hk]
    exact (tensorCodomainIncludeRight_flat f g
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r)))).comp
        (RingHom.Flat.of_bijective e.bijective)
  letI : Module.Flat (P' ⊗[A'] A) (Localization.Away r ⊗[A'] A) :=
    RingHom.flat_algebraMap_iff.mp hkflat
  have hflat := relativeFlat_extendScalars (Q := Localization.Away r ⊗[A'] A) M hMflat
  letI := hflat
  let c := ((ModuleCat.extendScalarsComp (tensorCodomainIncludeRight f g)
      e.toRingHom).app M).symm ≪≫
    eqToIso (congrArg (fun h => (ModuleCat.extendScalars h).obj M) hk.symm)
  exact Module.Flat.of_linearEquiv
    (((ModuleCat.restrictScalars (algebraMap A (Localization.Away r ⊗[A'] A))).mapIso c).toLinearEquiv)

end RelativeAway

/-- Changing the target by a ring equivalence preserves strict projective lifts.
The source complex is unchanged; the quotient maps commute with the equivalence. -/
theorem existsBoundedAboveProjectiveLift_of_ringEquiv
    {B T T' : Type u} [CommRing B] [CommRing T] [CommRing T']
    (φ : B →+* T) (φ' : B →+* T') (e : T ≃+* T')
    (he : e.toRingHom.comp φ = φ') (N : ModuleCat.{u} T)
    (h : existsBoundedAboveProjectiveLift φ'
      (CategoryTheory.ModuleCat.single0 ((ModuleCat.extendScalars e.toRingHom).obj N))) :
    existsBoundedAboveProjectiveLift φ (CategoryTheory.ModuleCat.single0 N) := by
  let E := ModuleCat.extendScalars e.toRingHom
  let F := ModuleCat.restrictScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  let η : 𝟭 (ModuleCat.{u} T) ≅ E ⋙ F :=
    asIso (ModuleCat.extendRestrictScalarsAdj e.toRingHom).unit
  let cmp : ModuleCat.extendScalars φ ≅ ModuleCat.extendScalars φ' ⋙ F :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ η ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((ModuleCat.extendScalarsComp φ e.toRingHom).symm ≪≫
        eqToIso (congrArg ModuleCat.extendScalars he)) F
  obtain ⟨P, a, hP, hp, ⟨i⟩⟩ := h
  refine ⟨P, a, hP, hp, ⟨?_⟩⟩
  exact DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex cmp (ComplexShape.up ℤ)).app P) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).app P).symm ≪≫
    (F.mapDerivedCategoryFactors.app _).symm ≪≫
    F.mapDerivedCategory.mapIso i ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app (E.obj N) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} T) 0).mapIso (η.app N).symm

/-- An actual relative flat lift on the principal open annihilates the
unpostcomposed base-change image of the original ordinary obstruction. -/
theorem canonicalExtClass_baseChange_map_eq_zero_of_existsFlatLift_away
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [Module.Flat A' P']
    [(algebraMap A' A).IsSquareZeroExtension]
    (r : P') (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M))
    (hlift : CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away A' P' r M) :
    letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
    let f := algebraMap P' (P' ⊗[A'] A)
    let g := algebraMap P' (Localization.Away r)
    CategoryTheory.ModuleCat.Ext.FlatBaseChange.map
      (tensorCodomainIncludeRight f g) M (M ⊗ kernelModule f)
      (tensorCodomainIncludeRight_flat f g
        (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r))))
      2 (canonicalExtClass f M) = 0 := by
  letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
  let f := algebraMap P' (P' ⊗[A'] A)
  let g := algebraMap P' (Localization.Away r)
  letI := (tensorCodomainRingHom f g).toAlgebra
  let N := (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M
  let e := awayCancelEquiv (A' := A') (A := A) r
  let N' := (ModuleCat.extendScalars e.toRingHom).obj N
  letI : Module.Flat P' (Localization.Away r) := IsLocalization.flat _ (Submonoid.powers r)
  letI : Module.Flat A' (Localization.Away r) := Module.Flat.trans A' P' (Localization.Away r)
  have hN := (existsFlatLift_awayCancel_iff r N).mp
    (existsFlatLift_away_to_tensor r M hlift)
  have hd := (CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_iff_existsBoundedAboveDerivedLift
    (RingHom.IsSquareZeroExtension.surjective (f := algebraMap A' A))
    (RingHom.IsSquareZeroExtension.ker_isNilpotent (algebraMap A' A)) N'
    (awayBaseChange_relativeFlat r M hMflat)).mp hN
  apply (canonicalExtClass_baseChange_map_eq_zero_iff_of_flat f g
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r))) M).mpr
  apply canonicalExtClass_eq_zero_of_existsBoundedAboveProjectiveLift
  exact existsBoundedAboveProjectiveLift_of_ringEquiv (tensorCodomainRingHom f g)
    (algebraMap (Localization.Away r) (Localization.Away r ⊗[A'] A)) e.toRingEquiv
    (awayCancelEquiv_comp_left r) N hd

/-- Actual local relative flat lifts feed the finite-source detector for the same
ordinary obstruction. The ideal on the target is the image of the source ideal. -/
theorem canonicalExtClass_eq_zero_of_existsFlatLift_away_of_finite
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [Module.Flat A' P']
    [(algebraMap A' A).IsSquareZeroExtension]
    [IsNoetherianRing (P' ⊗[A'] A)]
    (M : ModuleCat.{u} (P' ⊗[A'] A)) [Module.Finite (P' ⊗[A'] A) M]
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M))
    {S : Type u} [CommRing S] [Algebra (P' ⊗[A'] A) S]
    (J' : Ideal P') (hJ : (J'.map (algebraMap P' (P' ⊗[A'] A))).FG)
    (hf : (algebraMap (P' ⊗[A'] A) S).Flat)
    (hquot : Function.Bijective ((algebraMap (P' ⊗[A'] A) S).quotientByIdeal
      (J'.map (algebraMap P' (P' ⊗[A'] A)))))
    (hloc : ∀ r ∈ J', CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away A' P' r M)
    (hS : letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
      CategoryTheory.ModuleCat.Ext.FlatBaseChange.map (algebraMap (P' ⊗[A'] A) S)
        M (M ⊗ kernelModule (algebraMap P' (P' ⊗[A'] A))) hf 2
        (canonicalExtClass (algebraMap P' (P' ⊗[A'] A)) M) = 0) :
    letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
    canonicalExtClass (algebraMap P' (P' ⊗[A'] A)) M = 0 := by
  letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
  let f := algebraMap P' (P' ⊗[A'] A)
  let K := M ⊗ kernelModule f
  let x := canonicalExtClass f M
  apply canonicalExtClass_eq_zero_of_localizations_of_finite f M (J'.map f) hJ hf hquot _ hS
  intro t ht
  obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective f
    (RingHom.IsSquareZeroExtension.surjective (f := f))).mp ht
  let g := algebraMap P' (Localization.Away r)
  let T := tensorCodomain f g
  let hflat := tensorCodomainIncludeRight_flat f g
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r)))
  have hz := canonicalExtClass_baseChange_map_eq_zero_of_existsFlatLift_away
    r M hMflat (hloc r hr)
  have hflat' : (algebraMap (P' ⊗[A'] A) T).Flat := hflat
  letI := CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_isIso_of_isNoetherianRing_of_finite
    M K hflat' 2
  have hT : (1 : T) ⊗ₜ[P' ⊗[A'] A] x = 0 := by
    apply (ModuleCat.mono_iff_injective
      (CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison M K hflat' 2)).mp inferInstance
    change CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison M K hflat' 2
      ((1 : T) ⊗ₜ[P' ⊗[A'] A] x) =
      CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison M K hflat' 2 0
    rw [CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_tmul_one, map_zero]
    exact hz
  have hL : (1 : Localization.Away (f r)) ⊗ₜ[P' ⊗[A'] A] x = 0 := by
    have h := congrArg (_root_.TensorProduct.map
      (awayTensorCodomainEquiv f r).symm.toLinearMap
      (LinearMap.id : Abelian.Ext M K 2 →ₗ[P' ⊗[A'] A] Abelian.Ext M K 2)) hT
    simpa using h
  rw [← CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_tmul_one]
  change CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison M K _ 2
    ((1 : Localization.Away (f r)) ⊗ₜ[P' ⊗[A'] A] x) = 0
  rw [hL, map_zero]

section GeneralCancellation

variable {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
  [Algebra A' A] [Algebra A' P']

/-- Cancellation with explicitly recorded equal scalar actions. The equality proofs
only transport the presentation of the tensor product. -/
def baseChangeCancelRingEquivAux {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q']
    (α : Algebra P' Q') (β : Algebra P' (P' ⊗[A'] A))
    (hα : α = (qAlg : Algebra P' Q'))
    (hβ : β = (Algebra.TensorProduct.leftAlgebra : Algebra P' (P' ⊗[A'] A))) :
    letI := α
    letI := β
    (@TensorProduct P' _ Q' (P' ⊗[A'] A) _ _
      α.toModule β.toModule) ≃+*
      Q' ⊗[A'] A := by
  subst α β
  exact (Algebra.TensorProduct.cancelBaseChange A' P' Q'
    Q' A).toRingEquiv

/-- The transported cancellation still has the usual pure-tensor formula. -/
theorem baseChangeCancelRingEquivAux_tmul {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q']
    (α : Algebra P' Q') (β : Algebra P' (P' ⊗[A'] A))
    (hα : α = (qAlg : Algebra P' Q'))
    (hβ : β = (Algebra.TensorProduct.leftAlgebra : Algebra P' (P' ⊗[A'] A)))
    (s : Q') (p : P') (a : A) :
    letI := α
    letI := β
    baseChangeCancelRingEquivAux (qAlg := qAlg) (Q' := Q') α β hα hβ
      (@TensorProduct.tmul P' _ Q' (P' ⊗[A'] A) _ _
        α.toModule β.toModule s (p ⊗ₜ[A'] a)) =
      ((algebraMap P' Q') p * s) ⊗ₜ[A'] a := by
  subst α β
  simp [baseChangeCancelRingEquivAux, Algebra.smul_def]

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation of the original base change, with its specified tensor formula. -/
def baseChangeCancelEquiv {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q'] :
    letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' Q')).toAlgebra
    tensorCodomain (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' Q') ≃ₐ[Q']
        Q' ⊗[A'] A := by
  letI := (algebraMap P' Q').toAlgebra
  letI := (algebraMap P' (P' ⊗[A'] A)).toAlgebra
  let e := baseChangeCancelRingEquivAux (qAlg := qAlg) (A' := A') (A := A) (P' := P') (Q' := Q')
    (algebraMap P' Q').toAlgebra
    (algebraMap P' (P' ⊗[A'] A)).toAlgebra
    (@toAlgebra_algebraMap P' Q' _ _ qAlg)
    (@toAlgebra_algebraMap P' (P' ⊗[A'] A) _ _ Algebra.TensorProduct.leftAlgebra)
  letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' Q')).toAlgebra
  letI : Module P' (P' ⊗[A'] A) := (algebraMap P' (P' ⊗[A'] A)).toAlgebra.toModule
  letI : Module P' Q' := (algebraMap P' Q').toAlgebra.toModule
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro x
  change e (x ⊗ₜ[P'] (1 ⊗ₜ[A'] (1 : A))) = _
  simp [e, baseChangeCancelRingEquivAux_tmul]

/-- Cancellation preserves the quotient map from the source algebra. -/
theorem baseChangeCancelEquiv_comp_left {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q'] :
    (baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')).toRingHom.comp
      (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
        (algebraMap P' Q')) =
      algebraMap Q' (Q' ⊗[A'] A) := by
  letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' Q')).toAlgebra
  ext x
  exact (baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')).commutes x

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation preserves the other side of the pushout square as well. -/
theorem baseChangeCancelEquiv_comp_right {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q'] :
    (baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')).toRingHom.comp
      (tensorCodomainIncludeRight (algebraMap P' (P' ⊗[A'] A))
        (algebraMap P' Q')) =
      (Algebra.TensorProduct.map (Algebra.ofId P' Q')
        (AlgHom.id A' A)).toRingHom := by
  ext x <;> simp +instances [baseChangeCancelEquiv, tensorCodomainIncludeRight,
    baseChangeCancelRingEquivAux_tmul, Algebra.smul_def]
  all_goals rfl

/-- Scalar extension along cancellation transports the actual relative lift predicate. -/
theorem existsFlatLift_baseChangeCancel_iff {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q']
    (N : ModuleCat.{u} (tensorCodomain (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' Q'))) :
    letI := (tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
      (algebraMap P' Q')).toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' Q' N ↔
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' Q'
        ((ModuleCat.extendScalars
          (baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')).toRingHom).obj N) := by
  let e := baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')
  let φ := tensorCodomainRingHom (algebraMap P' (P' ⊗[A'] A))
    (algebraMap P' Q')
  let E := ModuleCat.extendScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  have cmp (L : ModuleCat.{u} Q') :
      E.obj ((ModuleCat.extendScalars φ).obj L) ≅
        (ModuleCat.extendScalars
          (algebraMap Q' (Q' ⊗[A'] A))).obj L :=
    ((ModuleCat.extendScalarsComp φ e.toRingHom).app L).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj L)
        (baseChangeCancelEquiv_comp_left (P' := P') (Q' := Q')))
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨(cmp L).symm ≪≫ E.mapIso i⟩⟩
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨E.preimageIso (cmp L ≪≫ i)⟩⟩


/-- Relative flatness survives flat base change and the specified cancellation.
Only flatness over `A` is assumed. -/
theorem baseChange_relativeFlat [Module.Flat A' P']
    {Q' : Type u} [CommRing Q'] [qAlg : Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q'] [Module.Flat P' Q'] (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M)) :
    Module.Flat A ((ModuleCat.restrictScalars
      (algebraMap A (Q' ⊗[A'] A))).obj
      ((ModuleCat.extendScalars (baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')).toRingHom).obj
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight
          (algebraMap P' (P' ⊗[A'] A))
          (algebraMap P' Q'))).obj M))) := by
  let f := algebraMap P' (P' ⊗[A'] A)
  let g := algebraMap P' Q'
  letI := (tensorCodomainRingHom f g).toAlgebra
  let e := baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')
  let k : (P' ⊗[A'] A) →ₐ[A] (Q' ⊗[A'] A) :=
    { (Algebra.TensorProduct.map (Algebra.ofId P' Q')
        (AlgHom.id A' A)).toRingHom with
      commutes' := by
        intro a
        change (Algebra.TensorProduct.map (Algebra.ofId P' Q')
          (AlgHom.id A' A)) (1 ⊗ₜ[A'] a) = 1 ⊗ₜ[A'] a
        simp }
  have hk : k.toRingHom = e.toRingHom.comp (tensorCodomainIncludeRight f g) :=
    (baseChangeCancelEquiv_comp_right (P' := P') (Q' := Q')).symm
  letI := k.toRingHom.toAlgebra
  letI : IsScalarTower A (P' ⊗[A'] A) (Q' ⊗[A'] A) :=
    IsScalarTower.of_algebraMap_eq (fun a => (k.commutes a).symm)
  have hkflat : k.toRingHom.Flat := by
    rw [hk]
    exact (tensorCodomainIncludeRight_flat f g
      (RingHom.flat_algebraMap_iff.mpr inferInstance)).comp
        (RingHom.Flat.of_bijective e.bijective)
  letI : Module.Flat (P' ⊗[A'] A) (Q' ⊗[A'] A) :=
    RingHom.flat_algebraMap_iff.mp hkflat
  have hflat := relativeFlat_extendScalars (Q := Q' ⊗[A'] A) M hMflat
  letI := hflat
  let c := ((ModuleCat.extendScalarsComp (tensorCodomainIncludeRight f g)
      e.toRingHom).app M).symm ≪≫
    eqToIso (congrArg (fun h => (ModuleCat.extendScalars h).obj M) hk.symm)
  exact Module.Flat.of_linearEquiv
    (((ModuleCat.restrictScalars (algebraMap A (Q' ⊗[A'] A))).mapIso c).toLinearEquiv)

end GeneralCancellation


/-- The square-zero finite-module comparison in the canonical tensor presentation.
The quotient comparison is stated on the reduced square. Both directions concern
actual relative flat lifts; reflection detects the original Ext² obstruction.
Transport to arbitrary `Algebra.IsPushout` presentations is a separate step. -/
theorem existsFlatLift_iff_tensorBaseChange_of_finite
    {A' A P' Q' : Type u}
    [CommRing A'] [CommRing A] [CommRing P'] [CommRing Q']
    [Algebra A' A] [Algebra A' P'] [Algebra P' Q'] [Algebra A' Q']
    [IsScalarTower A' P' Q'] [Module.Flat A' P'] [Module.Flat P' Q']
    [(algebraMap A' A).IsSquareZeroExtension]
    [IsNoetherianRing (P' ⊗[A'] A)]
    (M : ModuleCat.{u} (P' ⊗[A'] A)) [Module.Finite (P' ⊗[A'] A) M]
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M))
    (J' : Ideal P')
    (hquot : Function.Bijective
      ((tensorCodomainIncludeRight (algebraMap P' (P' ⊗[A'] A))
        (algebraMap P' Q')).quotientByIdeal
          (J'.map (algebraMap P' (P' ⊗[A'] A)))))
    (hloc : ∀ r ∈ J', CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away A' P' r M) :
    let f := algebraMap P' (P' ⊗[A'] A)
    let g := algebraMap P' Q'
    letI := (tensorCodomainRingHom f g).toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' P' M ↔
      CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift A' Q'
        ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj M) := by
  let f := algebraMap P' (P' ⊗[A'] A)
  let g := algebraMap P' Q'
  let σ := tensorCodomainIncludeRight f g
  let φ := tensorCodomainRingHom f g
  letI := φ.toAlgebra
  let N := (ModuleCat.extendScalars σ).obj M
  have hg : g.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    have hc : φ.comp g = σ.comp f := by
      ext x
      exact tensorCodomain_commutes f g x
    refine ⟨(ModuleCat.extendScalars g).obj L,
      relativeFlat_extendScalars L hL, ⟨?_⟩⟩
    exact ((ModuleCat.extendScalarsComp g φ).app L).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj L) hc) ≪≫
      (ModuleCat.extendScalarsComp f σ).app L ≪≫
      (ModuleCat.extendScalars σ).mapIso i
  · intro hN
    letI := tensorAlgebraMap_isSquareZero (A' := A') (A := A) (P' := P')
    letI : Module.Flat A' Q' := Module.Flat.trans A' P' Q'
    let e := baseChangeCancelEquiv (A' := A') (A := A) (P' := P') (Q' := Q')
    let N' := (ModuleCat.extendScalars e.toRingHom).obj N
    have hN' := (existsFlatLift_baseChangeCancel_iff N).mp hN
    have hd := (CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_iff_existsBoundedAboveDerivedLift
      (RingHom.IsSquareZeroExtension.surjective (f := algebraMap A' A))
      (RingHom.IsSquareZeroExtension.ker_isNilpotent (algebraMap A' A)) N'
      (baseChange_relativeFlat M hMflat)).mp hN'
    have hproj := existsBoundedAboveProjectiveLift_of_ringEquiv φ
      (algebraMap Q' (Q' ⊗[A'] A)) e.toRingEquiv
      baseChangeCancelEquiv_comp_left N hd
    have hz := (canonicalExtClass_baseChange_map_eq_zero_iff_of_flat f g hg M).mpr
      (canonicalExtClass_eq_zero_of_existsBoundedAboveProjectiveLift φ N hproj)
    letI := σ.toAlgebra
    have hzero := canonicalExtClass_eq_zero_of_existsFlatLift_away_of_finite
      M hMflat J' (IsNoetherian.noetherian _) (tensorCodomainIncludeRight_flat f g hg)
      hquot hloc hz
    exact (canonicalExtClass_eq_zero_iff_existsFlatLift M hMflat).mp hzero


/-- A bijective source quotient comparison remains bijective after tensor base
change. This is the specified induced quotient map, with no flatness assumption. -/
theorem quotientByIdeal_tensor_bijective {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (J : Ideal R) (hJ : Function.Bijective ((algebraMap R S).quotientByIdeal J)) :
    Function.Bijective ((algebraMap T (S ⊗[R] T)).quotientByIdeal
      (J.map (algebraMap R T))) := by
  let g : (R ⧸ J) →ₐ[R] (S ⧸ J.map (algebraMap R S)) :=
    Ideal.quotientMapₐ _ (Algebra.ofId R S) Ideal.le_comap_map
  let e := AlgEquiv.ofBijective g hJ
  let e₁ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor T J
  let e₂ := Algebra.TensorProduct.congr e (AlgEquiv.refl : T ≃ₐ[R] T)
  let e₃ := Algebra.TensorProduct.quotientTensorEquiv (R := R) R T S (J.map (algebraMap R S))
  have hI : (J.map (algebraMap R T)).map (algebraMap T (S ⊗[R] T)) =
      (J.map (algebraMap R S)).map (algebraMap S (S ⊗[R] T)) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext r
    change (1 : S) ⊗ₜ[R] (algebraMap R T r) = algebraMap R S r ⊗ₜ[R] (1 : T)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  let e₄ := Ideal.quotientEquiv _ _ (RingEquiv.refl (S ⊗[R] T)) (by simpa using hI)
  have hc : (algebraMap T (S ⊗[R] T)).quotientByIdeal (J.map (algebraMap R T)) =
      (e₁.toRingEquiv.trans (e₂.toRingEquiv.trans (e₃.toRingEquiv.trans e₄))).toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ ((algebraMap T (S ⊗[R] T)) x) =
      e₄ (e₃ (e₂ (e₁ (Ideal.Quotient.mk _ x))))
    have he12 : e₂ (e₁ (Ideal.Quotient.mk _ x)) =
        (1 : S ⧸ J.map (algebraMap R S)) ⊗ₜ[R] x := by
      simp [e₁, e₂]
    rw [he12]
    change Ideal.Quotient.mk _ ((algebraMap T (S ⊗[R] T)) x) =
      Ideal.quotientMap _ (RingHom.id (S ⊗[R] T)) (by simpa using hI.symm.le)
        (Algebra.TensorProduct.quotientTensorEquiv (R := R) R T S _
          ((Ideal.Quotient.mk (J.map (algebraMap R S)) (1 : S)) ⊗ₜ[R] x))
    rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul, Ideal.quotientMap_mk]
    rfl
  rw [hc]
  exact (e₁.toRingEquiv.trans (e₂.toRingEquiv.trans (e₃.toRingEquiv.trans e₄))).bijective

/-- Transport between equal algebra actions, fixing both tensor factors.
Both the source and target actions are explicit to avoid instance diamonds. -/
def tensorCodomainNativeRingEquivAux {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [sAlg : Algebra R S] [tAlg : Algebra R T]
    (α : Algebra R S) (β : Algebra R T) (hα : α = sAlg) (hβ : β = tAlg) :
    @RingEquiv (@TensorProduct R _ S T _ _ α.toModule β.toModule)
      (@TensorProduct R _ S T _ _ sAlg.toModule tAlg.toModule)
      (letI := α; letI := β; inferInstance) (letI := sAlg; letI := tAlg; inferInstance)
      (letI := α; letI := β; inferInstance) (letI := sAlg; letI := tAlg; inferInstance) := by
  subst α β
  exact RingEquiv.refl _

/-- The equal-action transport fixes each pure tensor. -/
theorem tensorCodomainNativeRingEquivAux_tmul {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [sAlg : Algebra R S] [tAlg : Algebra R T]
    (α : Algebra R S) (β : Algebra R T) (hα : α = sAlg) (hβ : β = tAlg) (s : S) (t : T) :
    tensorCodomainNativeRingEquivAux (sAlg := sAlg) (tAlg := tAlg) α β hα hβ
      (@TensorProduct.tmul R _ S T _ _ α.toModule β.toModule s t) =
        @TensorProduct.tmul R _ S T _ _ sAlg.toModule tAlg.toModule s t := by
  subst α β
  rfl

/-- The map-first tensor pushout agrees with the native algebra tensor product. -/
def tensorCodomainNativeRingEquiv {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [sAlg : Algebra R S] [tAlg : Algebra R T] :
    tensorCodomain (algebraMap R T) (algebraMap R S) ≃+* (S ⊗[R] T) :=
  tensorCodomainNativeRingEquivAux (sAlg := sAlg) (tAlg := tAlg)
    (algebraMap R S).toAlgebra (algebraMap R T).toAlgebra
    toAlgebra_algebraMap toAlgebra_algebraMap

/-- The native presentation preserves the map from the left factor. -/
theorem tensorCodomainNativeRingEquiv_left {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] (s : S) :
    tensorCodomainNativeRingEquiv
      (tensorCodomainRingHom (algebraMap R T) (algebraMap R S) s) = s ⊗ₜ[R] (1 : T) :=
  tensorCodomainNativeRingEquivAux_tmul (R := R) (S := S) (T := T)
    (algebraMap R S).toAlgebra (algebraMap R T).toAlgebra
    toAlgebra_algebraMap toAlgebra_algebraMap s (1 : T)

/-- The native presentation preserves the map from the right factor. -/
theorem tensorCodomainNativeRingEquiv_right {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] (t : T) :
    tensorCodomainNativeRingEquiv
      (tensorCodomainIncludeRight (algebraMap R T) (algebraMap R S) t) = (1 : S) ⊗ₜ[R] t :=
  tensorCodomainNativeRingEquivAux_tmul (R := R) (S := S) (T := T)
    (algebraMap R S).toAlgebra (algebraMap R T).toAlgebra
    toAlgebra_algebraMap toAlgebra_algebraMap (1 : S) t

/-- Bijectivity of the induced quotient map is invariant under a commuting
equivalence of target rings. -/
theorem quotientByIdeal_bijective_of_equiv {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : R →+* T)
    (e : S ≃+* T) (he : e.toRingHom.comp f = g) (I : Ideal R)
    (hg : Function.Bijective (g.quotientByIdeal I)) :
    Function.Bijective (f.quotientByIdeal I) := by
  let eI := Ideal.quotientEquiv (I.map f) (I.map g) e (by
    rw [Ideal.map_map]
    change I.map g = I.map (e.toRingHom.comp f)
    rw [he])
  have hc (x : R ⧸ I) : eI (f.quotientByIdeal I x) = g.quotientByIdeal I x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (e (f x)) = Ideal.Quotient.mk _ (g x)
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun he x)
  constructor
  · intro x y hxy
    apply hg.1
    rw [← hc x, ← hc y, hxy]
  · intro y
    obtain ⟨x, hx⟩ := hg.2 (eI y)
    exact ⟨x, eI.injective ((hc x).trans hx)⟩

/-- The source quotient comparison supplies the reduced-square comparison
required by the obstruction detector in the map-first tensor presentation. -/
theorem quotientByIdeal_tensorCodomain_bijective {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (J : Ideal R) (hJ : Function.Bijective ((algebraMap R S).quotientByIdeal J)) :
    Function.Bijective ((tensorCodomainIncludeRight (algebraMap R T)
      (algebraMap R S)).quotientByIdeal (J.map (algebraMap R T))) := by
  exact quotientByIdeal_bijective_of_equiv _ _ tensorCodomainNativeRingEquiv
    (RingHom.ext tensorCodomainNativeRingEquiv_right) _
      (quotientByIdeal_tensor_bijective J hJ)

/-- The equivalence to a specified pushout, obtained by tensoring the given
source equivalence and using `Algebra.IsPushout.equiv`. -/
def tensorPushoutRingEquiv {R S T V U : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing V] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra R V] [Algebra R U]
    [Algebra S U] [Algebra V U] [IsScalarTower R S U] [IsScalarTower R V U]
    [Algebra.IsPushout R S V U] (e : T ≃ₐ[R] V) :
    tensorCodomain (algebraMap R T) (algebraMap R S) ≃+* U :=
  tensorCodomainNativeRingEquiv.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) e).toRingEquiv.trans
      (Algebra.IsPushout.equiv R S V U).toRingEquiv)

@[simp] theorem tensorPushoutRingEquiv_left {R S T V U : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing V] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra R V] [Algebra R U]
    [Algebra S U] [Algebra V U] [IsScalarTower R S U] [IsScalarTower R V U]
    [Algebra.IsPushout R S V U] (e : T ≃ₐ[R] V) (s : S) :
    tensorPushoutRingEquiv e
      (tensorCodomainRingHom (algebraMap R T) (algebraMap R S) s) = algebraMap S U s := by
  simp [tensorPushoutRingEquiv, tensorCodomainNativeRingEquiv_left,
    Algebra.IsPushout.equiv_tmul]

@[simp] theorem tensorPushoutRingEquiv_right {R S T V U : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing V] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra R V] [Algebra R U]
    [Algebra S U] [Algebra V U] [IsScalarTower R S U] [IsScalarTower R V U]
    [Algebra.IsPushout R S V U] (e : T ≃ₐ[R] V) (t : T) :
    tensorPushoutRingEquiv e
      (tensorCodomainIncludeRight (algebraMap R T) (algebraMap R S) t) = algebraMap V U (e t) := by
  simp [tensorPushoutRingEquiv, tensorCodomainNativeRingEquiv_right,
    Algebra.IsPushout.equiv_tmul]

open CategoryTheory.ModuleCat.NilpotentLift in
/-- The square-zero finite-module lifting comparison for arbitrary pushout squares.
All source-facing Noetherian, flatness and surjectivity conditions are explicit.
The quotient comparison is on `P' → Q'`, rather than an additional assumption on
its reduction. The canonical source module is restriction along
`Algebra.IsPushout.equiv`; the tensor comparison detects one and the same
`canonicalExtClass` of that module, then applies its flat-lift criterion. -/
theorem existsFlatLift_iff_pushout_of_finite
    {A' A P' P Q' Q : Type u}
    [CommRing A'] [CommRing A] [CommRing P'] [CommRing P] [CommRing Q'] [CommRing Q]
    [Algebra A' A] [Algebra A' P'] [Algebra A' Q']
    [Algebra A P] [Algebra P' P] [Algebra P' Q'] [Algebra P Q] [Algebra Q' Q]
    [Algebra A' P] [Algebra P' Q]
    [IsScalarTower A' A P] [IsScalarTower A' P' P] [IsScalarTower A' P' Q']
    [IsScalarTower P' P Q] [IsScalarTower P' Q' Q]
    (hpushAP : Algebra.IsPushout A' P' A P)
    (hpushPQ : Algebra.IsPushout P' Q' P Q)
    [IsNoetherianRing A'] [IsNoetherianRing A] [IsNoetherianRing P']
    [IsNoetherianRing P] [IsNoetherianRing Q'] [IsNoetherianRing Q]
    [Module.Flat A' P'] [Module.Flat P' Q'] [Module.Flat A P] [Module.Flat P Q]
    (hsurjA : Function.Surjective (algebraMap A' A))
    (hSquare : (RingHom.ker (algebraMap A' A)) ^ 2 = ⊥)
    (_hsurjP : Function.Surjective (algebraMap P' P))
    (_hsurjQ : Function.Surjective (algebraMap Q' Q))
    (J' : Ideal P')
    (hJ : Function.Bijective ((algebraMap P' Q').quotientByIdeal J'))
    (M : ModuleCat.{u} P) [Module.Finite P M]
    (hMflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P)).obj M))
    (hloc : ∀ g ∈ J', existsFlatLift_away A' P' g M) :
    existsFlatLift A' P' M ↔
      existsFlatLift A' Q' ((ModuleCat.extendScalars (algebraMap P Q)).obj M) := by
  letI := hpushAP
  letI := hpushPQ
  letI : (algebraMap A' A).IsSquareZeroExtension := ⟨hsurjA, hSquare⟩
  let P₀ := P' ⊗[A'] A
  let e := Algebra.IsPushout.equiv A' P' A P
  let N := (ModuleCat.restrictScalars e.toRingHom).obj M
  letI : IsNoetherianRing P₀ := isNoetherianRing_of_ringEquiv P e.symm.toRingEquiv
  letI : Module.Finite P₀ N := finite_restrictScalars_of_ringEquiv e.toRingEquiv M
  have he : e.toRingHom.comp (algebraMap P' P₀) = algebraMap P' P := by
    ext x
    exact e.commutes x
  have heA : (algebraMap A P) = e.toRingHom.comp (algebraMap A P₀) := by
    ext x
    change algebraMap A P x = e ((1 : P') ⊗ₜ[A'] x)
    simp [e, Algebra.IsPushout.equiv_tmul]
  have hNflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P₀)).obj N) := by
    letI := hMflat
    let c := (ModuleCat.restrictScalarsComp' (algebraMap A P₀) e.toRingHom
      (algebraMap A P) heA).app M
    exact Module.Flat.of_linearEquiv c.symm.toLinearEquiv
  have hlocN : ∀ r ∈ J', existsFlatLift_away A' P' r N := by
    intro r hr
    exact (existsFlatLift_away_restrictScalars_iff_of_ringEquiv e.toRingEquiv he r M).mpr (hloc r hr)
  have hquot := quotientByIdeal_tensorCodomain_bijective (T := P₀) J' hJ
  have hiff := existsFlatLift_iff_tensorBaseChange_of_finite N hNflat J' hquot hlocN
  let f := algebraMap P' P₀
  let g := algebraMap P' Q'
  let σ := tensorCodomainIncludeRight f g
  let φ := tensorCodomainRingHom f g
  letI := φ.toAlgebra
  let d := tensorPushoutRingEquiv (S := Q') (U := Q) e
  have hdleft : d.toRingHom.comp φ = algebraMap Q' Q := by
    ext x
    exact tensorPushoutRingEquiv_left e x
  have hdright : d.toRingHom.comp σ = (algebraMap P Q).comp e.toRingHom := by
    apply RingHom.ext
    intro x
    exact tensorPushoutRingEquiv_right e x
  have hrhs := (existsFlatLift_extendScalars_iff_of_ringEquiv
    (A' := A') (P' := Q') d hdleft ((ModuleCat.extendScalars σ).obj N)).trans
    (existsFlatLift_iso_iff (extendScalars_restrictScalarsIsoOfRingEquiv σ (algebraMap P Q)
      e.toRingEquiv d hdright M))
  exact (existsFlatLift_restrictScalars_iff_of_ringEquiv e.toRingEquiv he M).symm.trans (hiff.trans hrhs)

open CategoryTheory.ModuleCat.NilpotentLift in
/-- The algebra-stage vertical arrows are square-zero as well. The specified
successor pushout comparison transports the tensor quotient, with no choices. -/
theorem kernelPowerAlgebraStep_isSquareZero
    {R S : Type u} [CommRing R] [CommRing S]
    (P : Type u) [CommRing P] [Algebra R P] (f : R →+* S) (n : ℕ) :
    (KernelPower.algebraStep P f n).toRingHom.IsSquareZeroExtension := by
  letI : (algebraMap (KernelPower.stage f (n + 1))
      (KernelPower.stage f n)).IsSquareZeroExtension := by
    rw [Ideal.Quotient.powSuccAlgebra_algebraMap]
    exact KernelPower.step_isSquareZero f n
  let φ := algebraMap (KernelPower.algebraStage P f (n + 1))
    (KernelPower.algebraStage P f (n + 1) ⊗[KernelPower.stage f (n + 1)] KernelPower.stage f n)
  letI : φ.IsSquareZeroExtension := tensorAlgebraMap_isSquareZero
    (A' := KernelPower.stage f (n + 1)) (A := KernelPower.stage f n)
    (P' := KernelPower.algebraStage P f (n + 1))
  let e := KernelPower.stepBaseChangeEquiv P f n
  have he : e.toRingHom.comp φ = (KernelPower.algebraStep P f n).toRingHom :=
    KernelPower.stepBaseChangeEquiv_left P f n
  rw [← he]
  constructor
  · exact e.surjective.comp (RingHom.IsSquareZeroExtension.surjective (f := φ))
  · rw [RingHom.ker_comp_of_injective φ e.injective]
    exact RingHom.IsSquareZeroExtension.ker_sq_eq_bot (f := φ)

open CategoryTheory.ModuleCat.NilpotentLift in
/-- Nilpotent-kernel version of the finite-module pushout comparison (Stacks 0DZ2).
The positive kernel-power stages, their square-zero transitions and their tensor
comparisons are provided by `NilpotentLift.KernelPower`. Finite generation is
explicit, as required by the Ext base-change argument in the source proof.

The remaining proof obligation is the induction which chooses intermediate
module lifts preserving local liftability and compatibility with a target lift;
the square-zero existence equivalence alone does not supply this compatibility. -/
theorem existsFlatLift_iff_pushout_of_nilpotent_of_finite
    {A' A P' P Q' Q : Type u}
    [CommRing A'] [CommRing A] [CommRing P'] [CommRing P] [CommRing Q'] [CommRing Q]
    [Algebra A' A] [Algebra A' P'] [Algebra A' Q']
    [Algebra A P] [Algebra P' P] [Algebra P' Q'] [Algebra P Q] [Algebra Q' Q]
    [Algebra A' P] [Algebra P' Q]
    [IsScalarTower A' A P] [IsScalarTower A' P' P] [IsScalarTower A' P' Q']
    [IsScalarTower P' P Q] [IsScalarTower P' Q' Q]
    (hpushAP : Algebra.IsPushout A' P' A P)
    (hpushPQ : Algebra.IsPushout P' Q' P Q)
    [IsNoetherianRing A'] [IsNoetherianRing A] [IsNoetherianRing P']
    [IsNoetherianRing P] [IsNoetherianRing Q'] [IsNoetherianRing Q]
    [Module.Flat A' P'] [Module.Flat P' Q'] [Module.Flat A P] [Module.Flat P Q]
    (hsurjA : Function.Surjective (algebraMap A' A))
    (hker : IsNilpotent (RingHom.ker (algebraMap A' A)))
    (_hsurjP : Function.Surjective (algebraMap P' P))
    (_hsurjQ : Function.Surjective (algebraMap Q' Q))
    (J' : Ideal P')
    (hJ : Function.Bijective ((algebraMap P' Q').quotientByIdeal J'))
    (M : ModuleCat.{u} P) [Module.Finite P M]
    (hMflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P)).obj M))
    (hloc : ∀ g ∈ J', existsFlatLift_away A' P' g M) :
    existsFlatLift A' P' M ↔
      existsFlatLift A' Q' ((ModuleCat.extendScalars (algebraMap P Q)).obj M) :=
  sorry

end ModuleCat.SquareZeroExtension
