module

import all Mathlib.RingTheory.Grassmannian

public import ReasLib.AlgebraicGeometry.Grassmannian.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Grassmannian
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Grassmannian points on an affine scheme

The forward map takes the kernel of the actual map on global sections. The reverse map
sheafifies the module quotient and its `mkQ`. Target comparisons are induced by the quotient
universal property, rather than selected from an existence or bijectivity statement.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace AlgebraicGeometry.Grassmannian

variable {R : CommRingCat.{u}} {k n : ℕ}

/-- Identify the associated sheaf of `R^n` with the free module sheaf on the same basis. -/
def affineFreeIso (R : CommRingCat.{u}) (n : ℕ) :
    tilde (ModuleCat.of R (Fin n → R)) ≅
      (SheafOfModules.free.{u} (ULift.{u} (Fin n)) : (Spec R).Modules) :=
  (tilde.functor R).mapIso
    (((Finsupp.linearEquivFunOnFinite R R (Fin n)).symm.trans
      (Finsupp.domLCongr (Equiv.ulift.symm))).toModuleIso) ≪≫ tildeFinsupp _

/-- The standard coordinates on the global sections of the free module sheaf. -/
def affineFreeSectionsIso (R : CommRingCat.{u}) (n : ℕ) :
    ModuleCat.of R (Fin n → R) ≅
      moduleSpecΓFunctor.obj
        (SheafOfModules.free.{u} (ULift.{u} (Fin n)) : (Spec R).Modules) :=
  tilde.isoTop _ ≪≫ moduleSpecΓFunctor.mapIso (affineFreeIso R n)

namespace Quotient

/-- The actual quotient map on global sections, written in standard coordinates. -/
def affineSectionsMap (Q : Quotient k n (Spec R)) :
    ModuleCat.of R (Fin n → R) ⟶ moduleSpecΓFunctor.obj Q.module :=
  (affineFreeSectionsIso R n).hom ≫ moduleSpecΓFunctor.map Q.map

/-- The kernel of the actual map on sections, before imposing its Grassmannian properties. -/
def affineKernel (Q : Quotient k n (Spec R)) : Submodule R (Fin n → R) :=
  (affineSectionsMap Q).hom.ker

set_option backward.isDefEq.respectTransparency false in
/-- Adjunction identifies the sheafified section map with the original quotient map. -/
theorem affineSectionsMap_counit (Q : Quotient k n (Spec R)) :
    (tilde.functor R).map (affineSectionsMap Q) ≫ Q.module.fromTildeΓ =
      (affineFreeIso R n).hom ≫ Q.map :=
  (tilde.adjunction.homEquiv _ _).symm_apply_apply ((affineFreeIso R n).hom ≫ Q.map)

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-coherence follows directly from the local free-generator datum of the quotient. -/
theorem affine_isQuasicoherent (Q : Quotient k n (Spec R)) : Q.module.IsQuasicoherent := by
  obtain ⟨q, hq⟩ := Q.isLocallyFree.exists_rank_data
  letI : q.IsLocallyFreeData := hq.toIsLocallyFreeData
  letI : Q.module.IsLocallyFree := q.isLocallyFree
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The section map is epic: the tilde functor reflects epimorphisms and the target is
quasi-coherent, so the counit in the preceding identity is invertible. -/
theorem affineSectionsMap_epi (Q : Quotient k n (Spec R)) :
    Epi (affineSectionsMap Q) := by
  letI := affine_isQuasicoherent Q
  letI := Q.map_epi
  letI : IsIso Q.module.fromTildeΓ := inferInstance
  have h : Epi ((tilde.functor R).map (affineSectionsMap Q) ≫ Q.module.fromTildeΓ) := by
    rw [affineSectionsMap_counit]
    infer_instance
  exact (tilde.functor R).epi_of_epi_map ((epi_comp_iff_of_isIso _ _).mp h)

/-- The first-isomorphism comparison induced by the quotient universal property. Its formula
uses only `liftQ`, the tilde functor, and the tilde-Gamma counit. -/
def affineComparison (Q : Quotient k n (Spec R)) :
    tilde (ModuleCat.of R ((Fin n → R) ⧸ affineKernel Q)) ⟶ Q.module :=
  tilde.map (ModuleCat.ofHom
    ((affineKernel Q).liftQ (affineSectionsMap Q).hom le_rfl)) ≫ Q.module.fromTildeΓ

set_option backward.isDefEq.respectTransparency false in
/-- Affine exactness for the specified kernel-quotient comparison. This is a property of the
displayed canonical morphism, not an existence assertion choosing a target isomorphism. -/
theorem affineComparison_isIso (Q : Quotient k n (Spec R)) :
    IsIso (affineComparison Q) := by
  letI := affine_isQuasicoherent Q
  letI := affineSectionsMap_epi Q
  have hf := (ModuleCat.epi_iff_surjective (affineSectionsMap Q)).mp inferInstance
  let l :=
    ModuleCat.ofHom ((affineKernel Q).liftQ (affineSectionsMap Q).hom le_rfl)
  letI : IsIso l := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective ((affineKernel Q).liftQ (affineSectionsMap Q).hom le_rfl)
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      apply (Submodule.Quotient.eq _).mpr
      change (affineSectionsMap Q).hom (x - y) = 0
      exact (map_sub _ x y).trans (sub_eq_zero.mpr h)
    · intro y
      obtain ⟨x, hx⟩ := hf y
      exact ⟨(affineKernel Q).mkQ x, hx⟩
  change IsIso ((tilde.functor R).map l ≫ Q.module.fromTildeΓ)
  infer_instance

/-- The unique inverse of the specified kernel-quotient comparison (D1). -/
def affineTargetIso (Q : Quotient k n (Spec R)) :
    tilde (ModuleCat.of R ((Fin n → R) ⧸ affineKernel Q)) ≅ Q.module :=
  letI := affineComparison_isIso Q
  asIso (affineComparison Q)

@[simp] theorem affineTargetIso_hom (Q : Quotient k n (Spec R)) :
    (affineTargetIso Q).hom = affineComparison Q := rfl

/-- The kernel quotient has the required finite-projective and constant-rank properties. -/
theorem affineKernel_properties (Q : Quotient k n (Spec R)) :
    Module.Finite R ((Fin n → R) ⧸ affineKernel Q) ∧
      Module.Projective R ((Fin n → R) ⧸ affineKernel Q) ∧
        ∀ p, Module.rankAtStalk (R := R) ((Fin n → R) ⧸ affineKernel Q) p = n - k := by
  apply (Scheme.Modules.tilde_isFiniteLocallyFreeOfRank_iff_finite_projective_rankAtStalk
    (ModuleCat.of R ((Fin n → R) ⧸ affineKernel Q)) (n - k)).mp
  letI := Q.isLocallyFree
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso (affineTargetIso Q).symm

/-- Send an affine sheaf quotient to its actual kernel in `R^n`. -/
def toModule (Q : Quotient k n (Spec R)) :
    Module.Grassmannian R (Fin n → R) (n - k) where
  toSubmodule := affineKernel Q
  finite_quotient := (affineKernel_properties Q).1
  projective_quotient := (affineKernel_properties Q).2.1
  rankAtStalk_eq := (affineKernel_properties Q).2.2

@[simp] theorem toModule_toSubmodule (Q : Quotient k n (Spec R)) :
    (toModule Q).toSubmodule = (affineSectionsMap Q).hom.ker := rfl

end Quotient

set_option backward.isDefEq.respectTransparency false in
/-- Sheafify the actual quotient `R^n/N` and the actual quotient map `N.mkQ`. -/
def fromModule (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    Quotient k n (Spec R) where
  module := tilde (ModuleCat.of R ((Fin n → R) ⧸ N.toSubmodule))
  isLocallyFree :=
    (Scheme.Modules.tilde_isFiniteLocallyFreeOfRank_iff_finite_projective_rankAtStalk
      (ModuleCat.of R ((Fin n → R) ⧸ N.toSubmodule)) (n - k)).mpr
      ⟨N.finite_quotient, N.projective_quotient, N.rankAtStalk_eq⟩
  map := (affineFreeIso R n).inv ≫ tilde.map (ModuleCat.ofHom N.toSubmodule.mkQ)
  map_epi := by
    letI : Epi (ModuleCat.ofHom N.toSubmodule.mkQ) :=
      (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    change Epi ((affineFreeIso R n).inv ≫
      (tilde.functor R).map (ModuleCat.ofHom N.toSubmodule.mkQ))
    letI := Functor.preservesEpimorphisms_of_adjunction (tilde.adjunction (R := R))
    infer_instance

@[simp] theorem fromModule_module
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    (fromModule N).module = tilde (ModuleCat.of R ((Fin n → R) ⧸ N.toSubmodule)) := rfl

@[simp] theorem fromModule_map
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    (fromModule N).map =
      (affineFreeIso R n).inv ≫ tilde.map (ModuleCat.ofHom N.toSubmodule.mkQ) := rfl

namespace Quotient

set_option backward.isDefEq.respectTransparency false in
/-- The canonical target isomorphism preserves the original quotient map. -/
theorem affineTargetIso_fac (Q : Quotient k n (Spec R)) :
    (fromModule (toModule Q)).map ≫ (affineTargetIso Q).hom = Q.map := by
  change (affineFreeIso R n).inv ≫
    tilde.map (ModuleCat.ofHom (affineKernel Q).mkQ) ≫
      (tilde.map (ModuleCat.ofHom
        ((affineKernel Q).liftQ (affineSectionsMap Q).hom le_rfl)) ≫
        Q.module.fromTildeΓ) = _
  rw [← tilde.map_comp_assoc, ← ModuleCat.ofHom_comp,
    Submodule.liftQ_mkQ]
  change (affineFreeIso R n).inv ≫
    (tilde.functor R).map (affineSectionsMap Q) ≫ Q.module.fromTildeΓ = _
  rw [affineSectionsMap_counit]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Compatible target isomorphisms preserve the kernel of the actual map on sections. -/
theorem toModule_eq_of_rel {Q₁ Q₂ : Quotient k n (Spec R)} (h : Rel Q₁ Q₂) :
    toModule Q₁ = toModule Q₂ := by
  obtain ⟨e, he⟩ := h
  apply Module.Grassmannian.ext
  have hm : affineSectionsMap Q₁ ≫ moduleSpecΓFunctor.map e.hom =
      affineSectionsMap Q₂ := by
    simp only [affineSectionsMap, Category.assoc, ← Functor.map_comp]
    rw [he]
  ext x
  change (affineSectionsMap Q₁).hom x = 0 ↔ (affineSectionsMap Q₂).hom x = 0
  rw [← hm]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.map e.hom)).injective).symm

/-- Sheafifying the kernel quotient recovers the given quotient with its map. -/
theorem fromModule_toModule_rel (Q : Quotient k n (Spec R)) :
    Rel (fromModule (toModule Q)) Q :=
  ⟨affineTargetIso Q, affineTargetIso_fac Q⟩

end Quotient

set_option backward.isDefEq.respectTransparency false in
/-- The section map of the sheafified quotient is `mkQ`, followed by the native tilde unit. -/
theorem affineSectionsMap_fromModule
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    Quotient.affineSectionsMap (fromModule N) =
      ModuleCat.ofHom N.toSubmodule.mkQ ≫ (tilde.isoTop _).hom := by
  simp only [Quotient.affineSectionsMap, affineFreeSectionsIso, fromModule,
    Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((tilde.toTildeΓNatIso (R := R)).hom.naturality
    (ModuleCat.ofHom N.toSubmodule.mkQ)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Taking sections and then the kernel recovers the original submodule. -/
theorem toModule_fromModule
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    Quotient.toModule (fromModule N) = N := by
  apply Module.Grassmannian.ext
  change (Quotient.affineSectionsMap (fromModule N)).hom.ker = N.toSubmodule
  rw [affineSectionsMap_fromModule]
  ext x
  change (tilde.isoTop (ModuleCat.of R ((Fin n → R) ⧸ N.toSubmodule))).hom.hom
    (N.toSubmodule.mkQ x) = 0 ↔ x ∈ N.toSubmodule
  rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (tilde.isoTop (ModuleCat.of R ((Fin n → R) ⧸ N.toSubmodule))).hom).injective]
  exact Submodule.Quotient.mk_eq_zero _

/-- The forward map on the original sheaf-quotient classes. -/
def affineToModule : _root_.Quotient (quotientSetoid k n (Spec R)) →
    Module.Grassmannian R (Fin n → R) (n - k) :=
  _root_.Quotient.lift Quotient.toModule (fun _ _ h ↦ Quotient.toModule_eq_of_rel h)

@[simp] theorem affineToModule_mk (Q : Quotient k n (Spec R)) :
    affineToModule (_root_.Quotient.mk _ Q) = Quotient.toModule Q := rfl

/-- The reverse map uses the class of the actual sheafified quotient. -/
def moduleToAffine (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    _root_.Quotient (quotientSetoid k n (Spec R)) :=
  _root_.Quotient.mk _ (fromModule N)

@[simp] theorem affineToModule_moduleToAffine
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    affineToModule (moduleToAffine N) = N := toModule_fromModule N

@[simp] theorem moduleToAffine_affineToModule
    (Q : _root_.Quotient (quotientSetoid k n (Spec R))) :
    moduleToAffine (affineToModule Q) = Q := by
  induction Q using _root_.Quotient.inductionOn with
  | _ Q => exact _root_.Quotient.sound (Quotient.fromModule_toModule_rel Q)

/-- Explicit affine comparison, with the two inverse functions defined above. -/
def affineEquiv (R : CommRingCat.{u}) (k n : ℕ) :
    _root_.Quotient (quotientSetoid k n (Spec R)) ≃
      Module.Grassmannian R (Fin n → R) (n - k) where
  toFun := affineToModule
  invFun := moduleToAffine
  left_inv := moduleToAffine_affineToModule
  right_inv := affineToModule_moduleToAffine


/-- Transport a module Grassmannian point by a linear equivalence of its source. The induced
quotient equivalence is the explicit quotient map of `e` and `e.symm`. -/
def transportModulePoint {S : Type*} [CommRing S]
    {M : Type v} [AddCommGroup M] [Module S M]
    {M' : Type w} [AddCommGroup M'] [Module S M'] {r : ℕ}
    (e : M ≃ₗ[S] M') (N : Module.Grassmannian S M r) :
    Module.Grassmannian S M' r where
  toSubmodule := N.toSubmodule.map e.toLinearMap
  finite_quotient := Module.Finite.equiv
    (Submodule.Quotient.equiv N.toSubmodule _ e rfl)
  projective_quotient := Module.Projective.of_equiv
    (Submodule.Quotient.equiv N.toSubmodule _ e rfl)
  rankAtStalk_eq p := by
    rw [← Module.rankAtStalk_eq_of_equiv
      (Submodule.Quotient.equiv N.toSubmodule _ e rfl)]
    exact N.rankAtStalk_eq p

@[simp] theorem transportModulePoint_toSubmodule {S : Type*} [CommRing S]
    {M : Type v} [AddCommGroup M] [Module S M]
    {M' : Type w} [AddCommGroup M'] [Module S M'] {r : ℕ}
    (e : M ≃ₗ[S] M') (N : Module.Grassmannian S M r) :
    (transportModulePoint e N).toSubmodule = N.toSubmodule.map e.toLinearMap := rfl


/-- Canonical coordinates on the base change of the standard free module. -/
def baseChangeCoordinates {A : Type u} [CommRing A] [Algebra R A] (n : ℕ) :
    (A ⊗[R] (Fin n → R)) ≃ₗ[A] (Fin n → A) :=
  Algebra.TensorProduct.equivPiOfFiniteBasis A (Pi.basisFun R (Fin n))

@[simp] theorem baseChangeCoordinates_tmul {A : Type u} [CommRing A] [Algebra R A]
    (n : ℕ) (a : A) (x : Fin n → R) (i : Fin n) :
    baseChangeCoordinates (R := R) (A := A) n (a ⊗ₜ[R] x) i =
      algebraMap R A (x i) * a := by
  simp [baseChangeCoordinates, Algebra.smul_def]

/-- Write a point in `R^n` in the tensor source model required by Mathlib's `map`. -/
def tensorModulePoint (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    Module.Grassmannian R (R ⊗[R] (Fin n → R)) (n - k) :=
  transportModulePoint (TensorProduct.lid R (Fin n → R)).symm N

/-- Scalar extension uses Mathlib's actual `map`, between the two explicit coordinate
transports. The algebra structure on the target is supplied by this ring morphism. -/
def moduleBaseChange {A : CommRingCat.{u}} (f : R ⟶ A)
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    Module.Grassmannian A (Fin n → A) (n - k) :=
  letI : Algebra R A := f.hom.toAlgebra
  transportModulePoint (baseChangeCoordinates (R := R) (A := A) n)
    (Module.Grassmannian.map (Algebra.ofId R A) (tensorModulePoint N))

/-- The underlying submodule is the kernel of Mathlib's actual base-change quotient map,
written in the coordinates `A ⊗[R] R^n ≃ A^n`. -/
theorem moduleBaseChange_toSubmodule {A : CommRingCat.{u}} (f : R ⟶ A)
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    letI : Algebra R A := f.hom.toAlgebra
    (moduleBaseChange f N).toSubmodule =
      ((Module.Grassmannian.baseChangeMkQ A (tensorModulePoint N).toSubmodule).comp
        (baseChangeCoordinates (R := R) (A := A) n).symm.toLinearMap).ker := by
  letI : Algebra R A := f.hom.toAlgebra
  change Submodule.map (baseChangeCoordinates (R := R) (A := A) n).toLinearMap
    (Module.Grassmannian.map (Algebra.ofId R A) (tensorModulePoint N)).toSubmodule = _
  rw [Module.Grassmannian.map_toSubmodule]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (Module.Grassmannian.baseChangeMkQ A (tensorModulePoint N).toSubmodule)
      ((baseChangeCoordinates (R := R) (A := A) n).symm
        ((baseChangeCoordinates (R := R) (A := A) n) y)) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact hy
  · intro hx
    exact ⟨(baseChangeCoordinates (R := R) (A := A) n).symm x,
      hx, (baseChangeCoordinates (R := R) (A := A) n).apply_symm_apply x⟩

/-- Explicit identification of the first-coordinate quotient of `R²` with `R`. -/
def coordinateQuotientEquiv (R : CommRingCat.{u}) :
    ((Fin 2 → R) ⧸ (LinearMap.proj (0 : Fin 2) : (Fin 2 → R) →ₗ[R] R).ker) ≃ₗ[R] R :=
  let p : (Fin 2 → R) →ₗ[R] R := LinearMap.proj 0
  { p.ker.liftQ p le_rfl with
    invFun := fun r ↦ p.ker.mkQ (Pi.single 0 r)
    left_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        apply (Submodule.Quotient.eq _).mpr
        change p ((Pi.single 0 (p x) : Fin 2 → R) - x) = 0
        simp [p]
    right_inv := by intro r; simp [p] }

/-- A concrete finite projective rank-one quotient, valid over every commutative ring,
including the zero ring. Its quotient map is first-coordinate projection. -/
def coordinateModulePoint (R : CommRingCat.{u}) :
    Module.Grassmannian R (Fin 2 → R) (2 - 1) where
  toSubmodule := (LinearMap.proj (0 : Fin 2) : (Fin 2 → R) →ₗ[R] R).ker
  finite_quotient := Module.Finite.equiv (coordinateQuotientEquiv R).symm
  projective_quotient := Module.Projective.of_equiv (coordinateQuotientEquiv R).symm
  rankAtStalk_eq p := by
    letI : Nontrivial R := p.nontrivial
    rw [Module.rankAtStalk_eq_of_equiv (coordinateQuotientEquiv R)]
    simp

/-- The zero quotient `R^n → 0`, realizing the boundary index `k = n`. -/
def zeroModulePoint (R : CommRingCat.{u}) (n : ℕ) :
    Module.Grassmannian R (Fin n → R) (n - n) where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by simp


section AffineBaseChange

open CategoryTheory.Limits

variable {A : CommRingCat.{u}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical coproduct comparison carries each concrete basis inclusion to the corresponding free-sheaf generator. -/
theorem affineTildeFinsupp_single (R : CommRingCat.{u}) (I : Type u) (i : I) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle i : R →ₗ[R] (I →₀ R))) ≫
      (tildeFinsupp I).hom = SheafOfModules.ιFree i := by
  let H : IsColimit ((tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R I)) :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R I)
  let e : (Discrete.functor fun (_ : I) ↦ ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor fun _ ↦ SheafOfModules.unit.{u} (Spec R).ringCatSheaf :=
    Discrete.natIso (fun _ ↦ tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
      ((IsColimit.precomposeHomEquiv e.symm _).symm H) (coproductIsCoproduct _) (Discrete.mk i)
  change 𝟙 (tilde (ModuleCat.of R R)) ≫
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle i : R →ₗ[R] (I →₀ R))) ≫
    (tildeFinsupp I).hom = SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) i at h
  simpa only [Category.id_comp] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The specified affine change-of-rings comparison agrees with the canonical pullback of the unit. Under the two adjunctions this is checked on the element `1`. -/
theorem affineUnit_pullback (f : R ⟶ A) :
    letI : Algebra R A := f.hom.toAlgebra
    SheafOfModules.pullbackObjUnitToUnit
        (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) =
    (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R R) ≫
      tilde.map (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap) := by
  letI : Algebra R A := f.hom.toAlgebra
  change (SheafOfModules.pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) :
      (Scheme.Modules.pullback (Spec.map f)).obj (tilde (ModuleCat.of R R)) ⟶
        tilde (ModuleCat.of A A)) = _
  apply ((tilde.ChangeOfRings.Pullback.restrictAdjunction f).homEquiv
    (ModuleCat.of R R) (tilde (ModuleCat.of A A))).injective
  have hp : (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv
      (tilde (ModuleCat.of R R)) (tilde (ModuleCat.of A A))
      (SheafOfModules.pullbackObjUnitToUnit
        (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom)) =
      SheafOfModules.unitToPushforwardObjUnit
        (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  conv_rhs => erw [Adjunction.homEquiv_naturality_right]
  rw [tilde.ChangeOfRings.Pullback.hom_app_homEquiv f (ModuleCat.of R R)]
  rw [tilde.ChangeOfRings.Pullback.restrictAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_apply,
    tilde.ChangeOfRings.Pullback.adjunction, Adjunction.comp_homEquiv]
  change (tilde.adjunction (R := R)).homEquiv (ModuleCat.of R R)
      ((Scheme.Modules.pushforward (Spec.map f)).obj (tilde (ModuleCat.of A A)))
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv
        (tilde (ModuleCat.of R R)) (tilde (ModuleCat.of A A))
        (SheafOfModules.pullbackObjUnitToUnit
          (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom))) ≫
        (ModuleSpecΓ.pushforwardIso f).hom.app (tilde (ModuleCat.of A A)) = _
  rw [hp, Adjunction.homEquiv_unit]
  rw [tilde.ChangeOfRings.Pullback.extendAdjunction, Adjunction.comp_unit_app]
  simp only [Functor.comp_map, Category.assoc]
  erw [← Functor.map_comp]
  have hn := ((tilde.adjunction (R := A)).unit.naturality
    (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap)).symm
  change (tilde.adjunction (R := A)).unit.app
      ((ModuleCat.extendScalars f.hom).obj (ModuleCat.of R R)) ≫
      moduleSpecΓFunctor.map (tilde.map
        (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap)) =
    ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ≫
      (tilde.adjunction (R := A)).unit.app (ModuleCat.of A A) at hn
  rw [hn, Functor.map_comp]
  ext
  change (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv 1) =
    (Scheme.ΓSpecIso A).inv
      ((TensorProduct.AlgebraTensorModule.rid R A A) ((1 : A) ⊗ₜ[R] (1 : R)))
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensor the actual first-isomorphism comparison of the surjective section map. This identifies the native base-change kernel without identifying a tensor product of kernels with a kernel. -/
theorem Quotient.moduleBaseChange_kernel (f : R ⟶ A) (Q : Quotient k n (Spec R)) :
    letI : Algebra R A := f.hom.toAlgebra
    (moduleBaseChange f Q.toModule).toSubmodule =
      (((Quotient.affineSectionsMap Q).hom.baseChange A).comp
        (baseChangeCoordinates (R := R) (A := A) n).symm.toLinearMap).ker := by
  letI : Algebra R A := f.hom.toAlgebra
  rw [moduleBaseChange_toSubmodule]
  let q := (Quotient.affineSectionsMap Q).hom
  have hq : Function.Surjective q :=
    (ModuleCat.epi_iff_surjective _).mp (Quotient.affineSectionsMap_epi Q)
  let l := TensorProduct.lid R (Fin n → R)
  let q' := q.comp l.toLinearMap
  have hker : q'.ker = (tensorModulePoint Q.toModule).toSubmodule := by
    ext x
    change q (l x) = 0 ↔ x ∈ (Quotient.affineKernel Q).map l.symm.toLinearMap
    constructor
    · intro hx
      exact ⟨l x, hx, l.symm_apply_apply x⟩
    · rintro ⟨y, hy, hxy⟩
      subst x
      change q y = 0 at hy
      simpa using hy
  let e := q'.quotKerEquivOfSurjective (hq.comp l.surjective)
  have hcomp : q.baseChange A =
      ((e.baseChange R A).toLinearMap).comp
        (Module.Grassmannian.baseChangeMkQ A q'.ker) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp [Module.Grassmannian.baseChangeMkQ,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearMap.baseChange_tmul,
        LinearMap.quotKerEquivOfSurjective_apply_mk, e, q', l]
    | add x y hx hy => simp only [map_add, LinearMap.comp_apply] at *; rw [hx, hy]
  rw [← hker, hcomp, LinearMap.comp_assoc, LinearEquiv.ker_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The standard coordinate inclusion is the corresponding generator of the free sheaf. -/
theorem affineFreeIso_single (R : CommRingCat.{u}) (n : ℕ) (i : Fin n) :
    tilde.map (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i)) ≫
      (affineFreeIso R n).hom = SheafOfModules.ιFree (ULift.up i) := by
  let e := ((Finsupp.linearEquivFunOnFinite R R (Fin n)).symm.trans
    (Finsupp.domLCongr (Equiv.ulift.symm))).toModuleIso
  have hb : ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i) ≫ e.hom =
      ModuleCat.ofHom (Finsupp.lsingle (ULift.up i) : R →ₗ[R] (ULift.{u} (Fin n) →₀ R)) := by
    ext r
    simp [e]
  change (tilde.functor R).map _ ≫
    ((tilde.functor R).map e.hom ≫ (tildeFinsupp (ULift.{u} (Fin n))).hom) = _
  rw [← Functor.map_comp_assoc, hb]
  exact affineTildeFinsupp_single R _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical tensor coordinates preserve the standard basis inclusions. -/
theorem baseChangeCoordinates_single (f : R ⟶ A) (i : Fin n) :
    letI : Algebra R A := f.hom.toAlgebra
    (ModuleCat.extendScalars f.hom).map
        (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i)) ≫
      ModuleCat.ofHom (baseChangeCoordinates (R := R) (A := A) n).toLinearMap =
    ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ≫
      ModuleCat.ofHom (LinearMap.single A (fun _ : Fin n ↦ A) i) := by
  letI : Algebra R A := f.hom.toAlgebra
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    ext j
    change baseChangeCoordinates (R := R) (A := A) n (a ⊗ₜ[R] (Pi.single i r : Fin n → R)) j =
      (Pi.single i (r • a) : Fin n → A) j
    by_cases h : j = i <;>
      simp [baseChangeCoordinates_tmul, h,
        RingHom.algebraMap_toAlgebra]
  | add x y hx hy => simp only [map_add] at *; rw [hx, hy]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The two specified free-source comparisons commute. The proof checks every standard basis inclusion, using the canonical pullback of the unit. -/
theorem affineFreeIso_pullback (f : R ⟶ A) (n : ℕ) :
    letI : Algebra R A := f.hom.toAlgebra
    (Scheme.Modules.pullback (Spec.map f)).map (affineFreeIso R n).hom ≫
      (SheafOfModules.pullbackObjFreeIso
        (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom)
        (ULift.{u} (Fin n))).hom =
    (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R (Fin n → R)) ≫
      tilde.map (ModuleCat.ofHom (baseChangeCoordinates (R := R) (A := A) n).toLinearMap) ≫
      (affineFreeIso A n).hom := by
  letI : Algebra R A := f.hom.toAlgebra
  letI : (TopologicalSpace.Opens.map (Spec.map f).base).Final :=
    CategoryTheory.final_of_representablyFlat (TopologicalSpace.Opens.map (Spec.map f).base)
  let P := Scheme.Modules.pullback (Spec.map f)
  let F := affineFreeIso R n
  apply (cancel_epi (P.map F.inv)).mp
  apply Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit P _ _
    (SheafOfModules.isColimitFreeCofan (R := (Spec R).ringCatSheaf) (ULift.{u} (Fin n))))
  intro i
  have hi : SheafOfModules.ιFree i ≫ F.inv =
      tilde.map (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i.down)) := by
    rw [← affineFreeIso_single R n i.down]
    simp [F]
  let c := baseChangeCoordinates (R := R) (A := A) n
  let b := ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i.down)
  have hu : SheafOfModules.pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) =
      (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R R) ≫
        tilde.map (ModuleCat.ofHom
          (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap) := by
    simpa only [tildeSelf, Iso.refl_hom, Functor.map_id, Category.id_comp] using affineUnit_pullback f
  calc
    _ = P.map (SheafOfModules.ιFree i) ≫
        (SheafOfModules.pullbackObjFreeIso
          (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom)
          (ULift.{u} (Fin n))).hom := by
      simp [P, F, ← Functor.map_comp_assoc]
    _ = SheafOfModules.pullbackObjUnitToUnit
        (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) ≫
          SheafOfModules.ιFree i :=
      SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ i
    _ = (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R R) ≫
        tilde.map (ModuleCat.ofHom
          (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap) ≫
            SheafOfModules.ιFree i := by rw [hu, Category.assoc]
    _ = (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R R) ≫
        tilde.map ((ModuleCat.extendScalars f.hom).map b) ≫
          tilde.map (ModuleCat.ofHom c.toLinearMap) ≫ (affineFreeIso A n).hom := by
      rw [← tilde.map_comp_assoc, baseChangeCoordinates_single f i.down,
        tilde.map_comp, Category.assoc, affineFreeIso_single]
    _ = P.map (tilde.map b) ≫
        (tilde.ChangeOfRings.Pullback.iso f).hom.app (ModuleCat.of R (Fin n → R)) ≫
          tilde.map (ModuleCat.ofHom c.toLinearMap) ≫ (affineFreeIso A n).hom := by
      erw [(tilde.ChangeOfRings.Pullback.iso f).hom.naturality_assoc b]
      rfl
    _ = _ := by
      change _ = P.map (SheafOfModules.ιFree i) ≫ P.map F.inv ≫ _
      rw [← Functor.map_comp_assoc, hi]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison from the pulled-back quotient sheaf to the sheaf of the tensor product of its sections: pull back the inverse counit and apply canonical affine change of rings. -/
def Quotient.affinePullbackIso (f : R ⟶ A) (Q : Quotient k n (Spec R)) :
    (Scheme.Modules.pullback (Spec.map f)).obj Q.module ≅
      tilde ((ModuleCat.extendScalars f.hom).obj (moduleSpecΓFunctor.obj Q.module)) :=
  letI := Quotient.affine_isQuasicoherent Q
  (Scheme.Modules.pullback (Spec.map f)).mapIso (asIso Q.module.fromTildeΓ).symm ≪≫
    (tilde.ChangeOfRings.Pullback.iso f).app _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified target comparison sends the pulled-back quotient map to the sheafification of the actual tensor extension of its section map in standard coordinates. -/
theorem Quotient.affinePullbackIso_fac (f : R ⟶ A) (Q : Quotient k n (Spec R)) :
    letI : Algebra R A := f.hom.toAlgebra
    (affineFreeIso A n).hom ≫ (Quotient.pullback (Spec.map f) Q).map ≫
      (Quotient.affinePullbackIso f Q).hom =
    tilde.map (ModuleCat.ofHom
      (((Quotient.affineSectionsMap Q).hom.baseChange A).comp
        (baseChangeCoordinates (R := R) (A := A) n).symm.toLinearMap)) := by
  letI : Algebra R A := f.hom.toAlgebra
  letI := Quotient.affine_isQuasicoherent Q
  let P := Scheme.Modules.pullback (Spec.map f)
  let C := tilde.ChangeOfRings.Pullback.iso f
  let E := SheafOfModules.pullbackObjFreeIso
    (RingedSpace.Hom.toRingCatSheafHom (Spec.map f).toShHom) (ULift.{u} (Fin n))
  let c := baseChangeCoordinates (R := R) (A := A) n
  let q := Quotient.affineSectionsMap Q
  have hc : (affineFreeIso A n).hom ≫ E.inv =
      tilde.map (ModuleCat.ofHom c.symm.toLinearMap) ≫
        C.inv.app (ModuleCat.of R (Fin n → R)) ≫ P.map (affineFreeIso R n).hom := by
    apply (cancel_mono E.hom).mp
    simp only [Category.assoc]
    rw [affineFreeIso_pullback f n]
    simp only [C, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id, Category.comp_id]
    change (affineFreeIso A n).hom =
      (tilde.functor A).map (ModuleCat.ofHom c.symm.toLinearMap) ≫
        (tilde.functor A).map (ModuleCat.ofHom c.toLinearMap) ≫ (affineFreeIso A n).hom
    rw [← Functor.map_comp_assoc]
    have hinv : ModuleCat.ofHom c.symm.toLinearMap ≫ ModuleCat.ofHom c.toLinearMap =
        𝟙 (ModuleCat.of A (Fin n → A)) := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (fun x ↦ c.apply_symm_apply x)
    rw [hinv]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  change (affineFreeIso A n).hom ≫ (E.inv ≫ P.map Q.map) ≫
    (P.map (asIso Q.module.fromTildeΓ).inv ≫ C.hom.app _) = _
  simp only [Category.assoc]
  rw [← Category.assoc (affineFreeIso A n).hom E.inv, hc]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Quotient.affineSectionsMap_counit]
  rw [Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    asIso_inv, IsIso.hom_inv_id, Category.comp_id]
  erw [C.hom.naturality q]
  simp only [Functor.comp_map, Iso.inv_hom_id_app_assoc]
  erw [← (tilde.functor A).map_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On global sections the specified pullback comparison sends the actual quotient map to `q.baseChange A` composed with the inverse standard-coordinate map. -/
theorem Quotient.affineSectionsMap_pullback (f : R ⟶ A) (Q : Quotient k n (Spec R)) :
    letI : Algebra R A := f.hom.toAlgebra
    Quotient.affineSectionsMap (Quotient.pullback (Spec.map f) Q) ≫
      moduleSpecΓFunctor.map (Quotient.affinePullbackIso f Q).hom ≫
        (tilde.isoTop _).inv =
      ModuleCat.ofHom (((Quotient.affineSectionsMap Q).hom.baseChange A).comp
        (baseChangeCoordinates (R := R) (A := A) n).symm.toLinearMap) := by
  letI : Algebra R A := f.hom.toAlgebra
  let s := ModuleCat.ofHom (((Quotient.affineSectionsMap Q).hom.baseChange A).comp
    (baseChangeCoordinates (R := R) (A := A) n).symm.toLinearMap)
  apply (cancel_mono (tilde.isoTop
    ((ModuleCat.extendScalars f.hom).obj (moduleSpecΓFunctor.obj Q.module))).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg ((tilde.adjunction (R := A)).homEquiv _ _) (Quotient.affinePullbackIso_fac f Q)
  change Quotient.affineSectionsMap (Quotient.pullback (Spec.map f) Q) ≫
    moduleSpecΓFunctor.map (Quotient.affinePullbackIso f Q).hom =
    (tilde.isoTop (ModuleCat.of A (Fin n → A))).hom ≫
      moduleSpecΓFunctor.map (tilde.map s) at h
  exact h.trans ((tilde.toTildeΓNatIso (R := A)).hom.naturality s).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the actual sheaf quotient along `Spec.map f` has the kernel given by Mathlib's `Module.Grassmannian.map`, transported into `A^n`. No flatness, nontriviality, or restriction on the indices is required. -/
theorem Quotient.toModule_pullback (f : R ⟶ A) (Q : Quotient k n (Spec R)) :
    Quotient.toModule (Quotient.pullback (Spec.map f) Q) =
      moduleBaseChange f (Quotient.toModule Q) := by
  letI : Algebra R A := f.hom.toAlgebra
  apply Module.Grassmannian.ext
  rw [Quotient.moduleBaseChange_kernel f Q]
  change (Quotient.affineSectionsMap (Quotient.pullback (Spec.map f) Q)).hom.ker = _
  let e := moduleSpecΓFunctor.mapIso (Quotient.affinePullbackIso f Q) ≪≫ (tilde.isoTop _).symm
  have hm := congrArg (fun g => (ModuleCat.Hom.hom g).ker) (Quotient.affineSectionsMap_pullback f Q)
  calc
    _ = (Quotient.affineSectionsMap (Quotient.pullback (Spec.map f) Q) ≫ e.hom).hom.ker := by
      ext x
      exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.hom).injective).symm
    _ = _ := hm

end AffineBaseChange


/-- The pointwise affine comparison commutes with pullback for every ring morphism.
The two coordinate transports in `moduleBaseChange` connect the source of `affineEquiv`
with the tensor-product sources in Mathlib's `Module.Grassmannian.map`. -/
theorem affineEquiv_naturality {A : CommRingCat.{u}} (f : R ⟶ A)
    (x : (functor k n).obj (Opposite.op (Spec R))) :
    affineEquiv A k n ((functor k n).map (Spec.map f).op x) =
      moduleBaseChange f (affineEquiv R k n x) := by
  refine _root_.Quotient.inductionOn x ?_
  intro Q
  exact Quotient.toModule_pullback f Q

/-- A sheafified module quotient gives a concrete input to affine naturality. -/
theorem affineEquiv_naturality_fromModule {A : CommRingCat.{u}} (f : R ⟶ A)
    (N : Module.Grassmannian R (Fin n → R) (n - k)) :
    affineEquiv A k n ((functor k n).map (Spec.map f).op (moduleToAffine N)) =
      moduleBaseChange f N := by
  rw [affineEquiv_naturality]
  change moduleBaseChange f (affineToModule (moduleToAffine N)) = moduleBaseChange f N
  rw [affineToModule_moduleToAffine]

/-- Quotient-ring base change is an instance of the same sheaf/module comparison; in
particular it does not assume that `R ⧸ I` is flat over `R`. -/
theorem affineEquiv_naturality_ideal (I : Ideal (R : Type u))
    (x : (functor k n).obj (Opposite.op (Spec R))) :
    affineEquiv (.of (R ⧸ I)) k n
        ((functor k n).map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).op x) =
      moduleBaseChange (CommRingCat.ofHom (Ideal.Quotient.mk I))
        (affineEquiv R k n x) :=
  affineEquiv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I)) x

/-- An integral point with quotient `ℤ² / ker(pr₀) ≃ ℤ`. This is a finite projective
quotient over a ring which is not a field. -/
def integerCoordinatePoint : (functor 1 2).obj (Opposite.op (Spec (.of ℤ))) :=
  moduleToAffine (coordinateModulePoint (.of ℤ))

/-- The explicit finite projective integer quotient survives the round trip through the
sheaf Grassmannian API, with its actual first-coordinate kernel. -/
theorem integerCoordinatePoint_affineEquiv :
    affineEquiv (.of ℤ) 1 2 integerCoordinatePoint = coordinateModulePoint (.of ℤ) :=
  affineToModule_moduleToAffine _

/-- The quotient-ring morphism used below is genuinely nonflat. -/
theorem integerModTwo_not_flat : ¬ Module.Flat ℤ (ℤ ⧸ (Ideal.span ({2} : Set ℤ))) := by
  intro h
  letI := h
  let I : Ideal ℤ := Ideal.span ({2} : Set ℤ)
  have htwo : (2 : ℤ ⧸ I) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 2))
  have hone : (1 : ℤ ⧸ I) ≠ 0 := by
    intro h1
    have hmem : (1 : ℤ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hdvd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
    norm_num at hdvd
  apply hone
  exact (smul_eq_zero_iff_right (M := ℤ ⧸ I) (show (2 : ℤ) ≠ 0 by decide)).mp (by
    simpa only [zsmul_eq_mul, Int.cast_ofNat, mul_one] using htwo)

/-- Actual base change of the integer projection quotient along the nonflat map
`ℤ → ℤ/(2)`, compared across both Grassmannian APIs. -/
theorem integerCoordinatePoint_modTwo_naturality :
    let I : Ideal ℤ := Ideal.span ({2} : Set ℤ)
    let f : CommRingCat.of ℤ ⟶ CommRingCat.of (ℤ ⧸ I) :=
      CommRingCat.ofHom (Ideal.Quotient.mk I)
    affineEquiv (.of (ℤ ⧸ I)) 1 2
        ((functor 1 2).map (Spec.map f).op integerCoordinatePoint) =
      moduleBaseChange f (coordinateModulePoint (.of ℤ)) := by
  exact affineEquiv_naturality_fromModule _ _

/-- The same concrete integer quotient can be pulled back to the zero ring `ℤ/(1)`.
Its rank-one condition on the empty spectrum is vacuous. -/
theorem integerCoordinatePoint_zeroRing_naturality :
    let I : Ideal ℤ := ⊤
    let f : CommRingCat.of ℤ ⟶ CommRingCat.of (ℤ ⧸ I) :=
      CommRingCat.ofHom (Ideal.Quotient.mk I)
    affineEquiv (.of (ℤ ⧸ I)) 1 2
        ((functor 1 2).map (Spec.map f).op integerCoordinatePoint) =
      moduleBaseChange f (coordinateModulePoint (.of ℤ)) := by
  exact affineEquiv_naturality_fromModule _ _

/-- The boundary `k = n` is tested on the actual zero quotient, over any ring map. -/
theorem zeroModulePoint_naturality {A : CommRingCat.{u}} (f : R ⟶ A) (n : ℕ) :
    affineEquiv A n n
        ((functor n n).map (Spec.map f).op (moduleToAffine (zeroModulePoint R n))) =
      moduleBaseChange (k := n) f (zeroModulePoint R n) :=
  affineEquiv_naturality_fromModule f _

end AlgebraicGeometry.Grassmannian
