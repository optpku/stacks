module

public import ReasLib.Algebra.Module.RelativeDualizing
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.Algebra.Module.RelativeDualizing.Comparison
public import ReasLib.Algebra.Module.RelativeDualizing.Localization
public import ReasLib.RingTheory.RingHom.FiniteType.QuasiFinite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Algebra.DualModule TensorProduct TensorProduct.Right

noncomputable section

universe u

namespace Algebra.RelativeDualizingModule

/-- An explicit finite/open presentation of a homomorphism of commutative rings. -/
structure Presentation {A B : CommRingCat.{u}} (phi : A ⟶ B) where
  /-- The finite intermediate algebra. -/
  finiteModel : CommRingCat.{u}
  /-- The map from the base to the finite model. -/
  toFinite : A ⟶ finiteModel
  /-- The map from the finite model to the target. -/
  toTarget : finiteModel ⟶ B
  /-- The two maps factor the presented homomorphism. -/
  fac : toFinite ≫ toTarget = phi
  /-- The intermediate algebra is finite over the base. -/
  finite : @Module.Finite A finiteModel _ _
    (@Algebra.toModule A finiteModel _ _ toFinite.hom.toAlgebra)
  /-- The target spectrum is open in the spectrum of the finite model. -/
  openImmersion : IsOpenImmersion (Spec.map toTarget)

namespace Presentation

/-- Construct a finite/open presentation from explicit ring maps and their defining laws. -/
def of {A B C : CommRingCat.{u}} {phi : A ⟶ B} (toFinite : A ⟶ C)
    (toTarget : C ⟶ B) (fac : toFinite ≫ toTarget = phi)
    (finite : @Module.Finite A C _ _
      (@Algebra.toModule A C _ _ toFinite.hom.toAlgebra))
    (openImmersion : IsOpenImmersion (Spec.map toTarget)) : Presentation phi where
  finiteModel := C
  toFinite := toFinite
  toTarget := toTarget
  fac := fac
  finite := finite
  openImmersion := openImmersion

/-- The algebra structures carried by a presentation form the required scalar tower. -/
theorem isScalarTower {A B : CommRingCat.{u}} {phi : A ⟶ B} (P : Presentation phi) :
    @IsScalarTower A P.finiteModel B P.toFinite.hom.toAlgebra.toSMul
      P.toTarget.hom.toAlgebra.toSMul phi.hom.toAlgebra.toSMul  := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom P.fac).symm

/-- Finite-type quasi-finiteness for the presented ring map, in algebra form. -/
theorem quasiFinite {A B : CommRingCat.{u}} {phi : A ⟶ B} (P : Presentation phi)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    @Algebra.FiniteType.QuasiFinite A B _ _ phi.hom.toAlgebra  := by
  letI := phi.hom.toAlgebra
  exact (RingHom.FiniteType.QuasiFinite.algebraMap_iff).mp h

/-- The relative dualizing module determined by an explicit finite/open presentation. -/
def module {A B : CommRingCat.{u}} {phi : A ⟶ B} (P : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) : ModuleCat B :=
  @RelativeDualizingModule.of A P.finiteModel B _ _ _ hA hB
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra
    (P.isScalarTower) (P.quasiFinite h) P.finite P.openImmersion

/-- The module of a presentation is the dual of its finite model extended to the target. -/
theorem module_eq {A B : CommRingCat.{u}} {phi : A ⟶ B} (P : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    P.module hA hB h =
      @RelativeDualizingModule.of A P.finiteModel B _ _ _ hA hB
        P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra
        P.isScalarTower (P.quasiFinite h) P.finite P.openImmersion := by
  rfl

/-- The original base action and the action through the finite model agree after simultaneous
principal localization. -/
theorem awayScalarTower {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (a : A) :
    @IsScalarTower A P.finiteModel (Localization.Away (phi.hom a))
      P.toFinite.hom.toAlgebra.toSMul
      (((algebraMap B (Localization.Away (phi.hom a))).comp
        P.toTarget.hom).toAlgebra.toSMul)
      (((algebraMap B (Localization.Away (phi.hom a))).comp
        phi.hom).toAlgebra.toSMul) := by
  letI := P.toFinite.hom.toAlgebra
  letI := ((algebraMap B (Localization.Away (phi.hom a))).comp P.toTarget.hom).toAlgebra
  letI := ((algebraMap B (Localization.Away (phi.hom a))).comp phi.hom).toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  exact congrArg (algebraMap B (Localization.Away (phi.hom a)))
    (congrArg (fun k : A ⟶ B ↦ k.hom x) P.fac).symm

/-- The source localization and the original base action agree on the localized target. -/
theorem awayLocalizedScalarTower {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (a : A) :
    @IsScalarTower A (Localization.Away a) (Localization.Away (phi.hom a))
      (inferInstance : SMul A (Localization.Away a))
      (Localization.Away.Relative.mapAlgebra phi.hom a).toSMul
      (((algebraMap B (Localization.Away (phi.hom a))).comp
        phi.hom).toAlgebra.toSMul) := by
  letI := phi.hom.toAlgebra
  letI := Localization.Away.Relative.mapAlgebra phi.hom a
  letI := ((algebraMap B (Localization.Away (phi.hom a))).comp phi.hom).toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  change algebraMap B (Localization.Away (phi.hom a)) (phi.hom x) =
    Localization.awayMap phi.hom a (algebraMap A (Localization.Away a) x)
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

/-- The explicit map from the localized finite model to the localized target. -/
noncomputable def awayToTarget {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (a : A) :
    Localization.Away (P.toFinite.hom a) →+*
      Localization.Away (phi.hom a) :=
  @RelativeDualizingModule.awayFactorMap A P.finiteModel
    (Localization.Away (phi.hom a)) _ _ _ P.toFinite.hom.toAlgebra
    (((algebraMap B (Localization.Away (phi.hom a))).comp
      P.toTarget.hom).toAlgebra)
    (((algebraMap B (Localization.Away (phi.hom a))).comp
      phi.hom).toAlgebra)
    (awayScalarTower P a) a
    (Localization.Away.Relative.mapAlgebra phi.hom a)
    (awayLocalizedScalarTower a)

/-- The localized finite-model map and localized open map factor the localized ring map. -/
theorem away_fac {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (a : A) :
    CommRingCat.ofHom (Localization.awayMap P.toFinite.hom a) ≫
        CommRingCat.ofHom (awayToTarget P a) =
      CommRingCat.ofHom (Localization.awayMap phi.hom a) := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  ext x
  change awayToTarget P a
    (Localization.awayMap P.toFinite.hom a (algebraMap A (Localization.Away a) x)) =
    Localization.awayMap phi.hom a (algebraMap A (Localization.Away a) x)
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    awayToTarget, RelativeDualizingModule.awayFactorMap, IsLocalization.Away.lift_eq]
  exact congrArg (algebraMap B (Localization.Away (phi.hom a)))
    (congrArg (fun k : A ⟶ B ↦ k.hom x) P.fac)

/-- Principal localization preserves finiteness of the finite model. -/
theorem away_finite {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (a : A) :
    @Module.Finite (Localization.Away a)
      (Localization.Away (P.toFinite.hom a)) _ _
      (@Algebra.toModule (Localization.Away a)
        (Localization.Away (P.toFinite.hom a)) _ _
        (Localization.Away.Relative.mapAlgebra P.toFinite.hom a)) := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.finite
  exact @RelativeDualizingModule.finiteAwayBase A P.finiteModel _ _
    P.toFinite.hom.toAlgebra hA P.finite a

/-- The map from the localized finite model to the localized target remains an open
immersion on spectra. -/
theorem away_openImmersion {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (a : A) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayToTarget P a))) := by
  exact @RelativeDualizingModule.openAwayBase A P.finiteModel
    (Localization.Away (phi.hom a)) _ _ _ P.toFinite.hom.toAlgebra
    (((algebraMap B (Localization.Away (phi.hom a))).comp P.toTarget.hom).toAlgebra)
    (((algebraMap B (Localization.Away (phi.hom a))).comp phi.hom).toAlgebra)
    (awayScalarTower P a)
    (@RelativeDualizingModule.openAwayTarget P.finiteModel B _ _
      P.toTarget.hom.toAlgebra P.openImmersion (phi.hom a))
    a (Localization.Away.Relative.mapAlgebra phi.hom a) (awayLocalizedScalarTower a)

/-- Simultaneously localizing a finite-type quasi-finite map preserves that property. -/
theorem away_quasiFinite {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    RingHom.FiniteType.QuasiFinite (Localization.awayMap phi.hom a) := by
  exact ⟨RingHom.finiteType_localizationPreserves.away phi.hom a
      (Localization.Away a) (Localization.Away (phi.hom a)) h.1,
    RingHom.QuasiFinite.isStableUnderBaseChange.localizationPreserves.away phi.hom a
      (Localization.Away a) (Localization.Away (phi.hom a)) h.2⟩

/-- The canonical base algebra structure on a target localization. -/
@[reducible]
def awayTargetAlgebra {A B : CommRingCat.{u}} (phi : A ⟶ B) (b : B) :
    Algebra A (Localization.Away b) :=
  @OreLocalization.instAlgebra B _ (Submonoid.powers b) _ A _ phi.hom.toAlgebra

/-- The canonical finite-model algebra structure on a target localization. -/
@[reducible]
def awayTargetFiniteAlgebra {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) : Algebra P.finiteModel (Localization.Away b) :=
  @OreLocalization.instAlgebra B _ (Submonoid.powers b) _ P.finiteModel _
    P.toTarget.hom.toAlgebra

/-- The original base action and the action through the finite model agree after
localizing only the target. -/
theorem awayTargetScalarTower {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) :
    @IsScalarTower A P.finiteModel (Localization.Away b)
      P.toFinite.hom.toAlgebra.toSMul
      (P.awayTargetFiniteAlgebra b).toSMul
      (awayTargetAlgebra phi b).toSMul := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := P.isScalarTower
  infer_instance

/-- Localizing only the target of a finite-type quasi-finite map preserves that
property. -/
theorem awayTarget_quasiFinite {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    RingHom.FiniteType.QuasiFinite
      ((algebraMap B (Localization.Away b)).comp phi.hom) := by
  exact ⟨(show (algebraMap B (Localization.Away b)).FiniteType from
    RingHom.finiteType_algebraMap.mpr inferInstance).comp h.1,
    (RingHom.quasiFinite_algebraMap.mpr
      (inferInstance : Algebra.QuasiFinite B (Localization.Away b))).comp h.2⟩

/-- The target-localized finite-model map factors the target-localized ring map. -/
theorem awayTarget_fac {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) :
    P.toFinite ≫ CommRingCat.ofHom
        ((algebraMap B (Localization.Away b)).comp P.toTarget.hom) =
      CommRingCat.ofHom
        ((algebraMap B (Localization.Away b)).comp phi.hom) := by
  change P.toFinite ≫ (P.toTarget ≫ CommRingCat.ofHom (algebraMap B (Localization.Away b))) = _
  rw [← Category.assoc, P.fac]
  rfl

/-- The target-localized map from the finite model remains an open immersion on spectra. -/
theorem awayTarget_openImmersion {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        ((algebraMap B (Localization.Away b)).comp P.toTarget.hom))) := by
  letI := P.toTarget.hom.toAlgebra
  exact RelativeDualizingModule.openAwayTarget P.finiteModel B P.openImmersion b

/-- The finite/open presentation obtained by localizing only its target ring. -/
noncomputable def awayTarget {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) :
    Presentation
      (CommRingCat.ofHom ((algebraMap B (Localization.Away b)).comp phi.hom)) where
  finiteModel := P.finiteModel
  toFinite := P.toFinite
  toTarget := CommRingCat.ofHom
    ((algebraMap B (Localization.Away b)).comp P.toTarget.hom)
  fac := awayTarget_fac P b
  finite := P.finite
  openImmersion := awayTarget_openImmersion P b

/-- The finite/open presentation obtained by simultaneously localizing the base, finite
model, and target at `a` and its images. -/
noncomputable def away {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (a : A) :
    Presentation (CommRingCat.ofHom (Localization.awayMap phi.hom a)) where
  finiteModel := CommRingCat.of (Localization.Away (P.toFinite.hom a))
  toFinite := CommRingCat.ofHom (Localization.awayMap P.toFinite.hom a)
  toTarget := CommRingCat.ofHom (awayToTarget P a)
  fac := away_fac P a
  finite := away_finite P hA a
  openImmersion := away_openImmersion P a

/-- The module of the localized presentation is canonically the localization of the original
relative dualizing module. -/
noncomputable def awayModuleIso {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    (P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a) ≅
      ModuleCat.of (Localization.Away (phi.hom a))
        (LocalizedModule.Away (phi.hom a) (P.module hA hB h)) :=
  @RelativeDualizingModule.awayIso A P.finiteModel B _ _ _
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra
    P.isScalarTower hA hB (P.quasiFinite h) P.finite P.openImmersion a

/-- The canonical relative dualizing module after localizing only the target. -/
abbrev awayTargetModule {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    ModuleCat (Localization.Away b) :=
  @RelativeDualizingModule.of A P.finiteModel (Localization.Away b) _ _ _
    hA inferInstance P.toFinite.hom.toAlgebra
    (P.awayTargetFiniteAlgebra b)
    (awayTargetAlgebra phi b)
    (P.awayTargetScalarTower b)
    (@RelativeDualizingModule.quasiFiniteAwayTarget A B _ _
      phi.hom.toAlgebra hA hB (P.quasiFinite h) b) P.finite
    (@RelativeDualizingModule.openAwayTarget P.finiteModel B _ _
      P.toTarget.hom.toAlgebra P.openImmersion b)

/-- The module of the target-localized presentation is canonically the localization of the
original relative dualizing module. -/
noncomputable def awayTargetModuleIso {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    ModuleCat.of (Localization.Away b)
        (LocalizedModule.Away b (P.module hA hB h)) ≅
      P.awayTargetModule hA hB h b :=
  @RelativeDualizingModule.awayTargetIso A P.finiteModel B _ _ _
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra
    P.isScalarTower hA hB (P.quasiFinite h) P.finite P.openImmersion b

/-- The target-localized presentation has the canonical target-localized module. -/
theorem awayTargetModule_eq {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    (P.awayTarget b).module hA inferInstance
        (P.awayTarget_quasiFinite hA hB h b) =
      P.awayTargetModule hA hB h b := by
  have hAlg : ((algebraMap B (Localization.Away b)).comp P.toTarget.hom).toAlgebra =
      P.awayTargetFiniteAlgebra b := by
    exact algebra_ext _ _ fun _ ↦ rfl
  let F (alg : Algebra P.finiteModel (Localization.Away b)) :
      ModuleCat (Localization.Away b) :=
    letI := P.toFinite.hom.toAlgebra
    letI := alg
    @ModuleCat.of (Localization.Away b) _
      (DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b) _
      TensorProduct.Right.module
  exact congrArg F hAlg

set_option backward.isDefEq.respectTransparency false in
/-- The module equality for target localization preserves pure tensors. -/
theorem awayTargetModule_eq_tmul {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    letI := P.toFinite.hom.toAlgebra
    ∀ (l : Module.Dual A P.finiteModel) (y : Localization.Away b),
      (eqToHom (P.awayTargetModule_eq hA hB h b)).hom
        (letI := ((algebraMap B (Localization.Away b)).comp P.toTarget.hom).toAlgebra
         (l ⊗ₜ[P.finiteModel] y :
           DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b)) =
        (letI := P.awayTargetFiniteAlgebra b
         (l ⊗ₜ[P.finiteModel] y :
           DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b)) := by
  letI := P.toFinite.hom.toAlgebra
  intro l y
  let F (alg : Algebra P.finiteModel (Localization.Away b)) :
      ModuleCat (Localization.Away b) :=
    letI := alg
    @ModuleCat.of (Localization.Away b) _
      (DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b) _
      TensorProduct.Right.module
  have transport (a₀ a₁ : Algebra P.finiteModel (Localization.Away b)) (e : a₀ = a₁) :
      (eqToHom (congrArg F e)).hom
        (letI := a₀; (l ⊗ₜ[P.finiteModel] y :
           DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b)) =
        (letI := a₁; (l ⊗ₜ[P.finiteModel] y :
           DualModule.of A P.finiteModel ⊗[P.finiteModel] Localization.Away b)) := by
    subst a₁
    rfl
  have hAlg : ((algebraMap B (Localization.Away b)).comp P.toTarget.hom).toAlgebra =
      P.awayTargetFiniteAlgebra b := by
    exact algebra_ext _ _ fun _ ↦ rfl
  exact transport
    (((algebraMap B (Localization.Away b)).comp P.toTarget.hom).toAlgebra)
    (P.awayTargetFiniteAlgebra b) hAlg

/-- Additivity of canonical restriction after localizing only the target. -/
theorem awayTargetRestriction_map_add {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B)
    (x y : P.module hA hB h) :
    (P.awayTargetModuleIso hA hB h b).hom
        (LocalizedModule.mkLinearMap (Submonoid.powers b)
          (P.module hA hB h) (x + y)) =
      (P.awayTargetModuleIso hA hB h b).hom
          (LocalizedModule.mkLinearMap (Submonoid.powers b)
            (P.module hA hB h) x) +
        (P.awayTargetModuleIso hA hB h b).hom
          (LocalizedModule.mkLinearMap (Submonoid.powers b)
            (P.module hA hB h) y) := by
  simp only [map_add]

/-- Semilinearity of canonical restriction after localizing only the target. -/
theorem awayTargetRestriction_map_smul {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b r : B)
    (x : P.module hA hB h) :
    (P.awayTargetModuleIso hA hB h b).hom
        (LocalizedModule.mkLinearMap (Submonoid.powers b)
          (P.module hA hB h) (r • x)) =
      algebraMap B (Localization.Away b) r •
        (P.awayTargetModuleIso hA hB h b).hom
          (LocalizedModule.mkLinearMap (Submonoid.powers b)
            (P.module hA hB h) x) := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul (Localization.Away b) r, map_smul]

/-- The canonical semilinear restriction to the target-localized presentation. -/
noncomputable def awayTargetRestriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    P.module hA hB h →ₛₗ[algebraMap B (Localization.Away b)]
      P.awayTargetModule hA hB h b where
  toFun x := (P.awayTargetModuleIso hA hB h b).hom
    (LocalizedModule.mkLinearMap (Submonoid.powers b) (P.module hA hB h) x)
  map_add' := awayTargetRestriction_map_add P hA hB h b
  map_smul' := awayTargetRestriction_map_smul P hA hB h b

/-- The linear view of target restriction is a module localization. -/
theorem awayTargetRestriction_isLocalizedModule
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    letI := Module.compHom (P.awayTargetModule hA hB h b)
      (algebraMap B (Localization.Away b))
    IsLocalizedModule (Submonoid.powers b)
      ({ toFun := P.awayTargetRestriction hA hB h b
         map_add' := (P.awayTargetRestriction hA hB h b).map_add
         map_smul' := (P.awayTargetRestriction hA hB h b).map_smulₛₗ } :
        P.module hA hB h →ₗ[B] P.awayTargetModule hA hB h b) := by
  letI := Module.compHom (P.awayTargetModule hA hB h b)
    (algebraMap B (Localization.Away b))
  letI : IsScalarTower B (Localization.Away b) (P.awayTargetModule hA hB h b) :=
    IsScalarTower.of_compHom _ _ _
  let e := (P.awayTargetModuleIso hA hB h b).toLinearEquiv.restrictScalars B
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers b)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) (P.module hA hB h)) e

/-- The inverse target comparison sends fixed restriction back to the numerator
with denominator one. -/
theorem awayTargetRestriction_awayTargetModuleIso {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B)
    (x : P.module hA hB h) :
    (P.awayTargetModuleIso hA hB h b).inv (P.awayTargetRestriction hA hB h b x) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) (P.module hA hB h) x := by
  exact (P.awayTargetModuleIso hA hB h b).toLinearEquiv.symm_apply_apply _

/-- Fixed target restriction localizes the coefficient of a pure tensor. -/
theorem awayTargetRestriction_tmul {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B) :
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := P.awayTargetFiniteAlgebra b
    ∀ (l : Module.Dual A P.finiteModel) (x : B),
      P.awayTargetRestriction hA hB h b (l ⊗ₜ[P.finiteModel] x) =
        l ⊗ₜ[P.finiteModel] algebraMap B (Localization.Away b) x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := P.isScalarTower
  letI := hA
  letI := hB
  letI := P.finite
  intro l x
  exact RelativeDualizingModule.awayTargetIso_hom_mk A P.finiteModel B
    (P.quasiFinite h) P.openImmersion b l x

/-- Additivity of the canonical principal-open restriction determined by
`awayModuleIso`. -/
theorem awayRestriction_map_add {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x y : P.module hA hB h) :
    (P.awayModuleIso hA hB h a).inv
        (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
          (P.module hA hB h) (x + y)) =
      (P.awayModuleIso hA hB h a).inv
          (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
            (P.module hA hB h) x) +
        (P.awayModuleIso hA hB h a).inv
          (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
            (P.module hA hB h) y) := by
  simp only [map_add]

/-- Semilinearity of the canonical principal-open restriction determined by
`awayModuleIso`. -/
theorem awayRestriction_map_smul {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (r : B) (x : P.module hA hB h) :
    (P.awayModuleIso hA hB h a).inv
        (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
          (P.module hA hB h) (r • x)) =
      algebraMap B (Localization.Away (phi.hom a)) r •
        (P.awayModuleIso hA hB h a).inv
          (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
            (P.module hA hB h) x) := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul (Localization.Away (phi.hom a)) r,
    map_smul]

/-- The canonical semilinear restriction from a presentation to its simultaneous
principal localization. -/
noncomputable def awayRestriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    P.module hA hB h →ₛₗ[algebraMap B (Localization.Away (phi.hom a))]
      (P.away hA a).module inferInstance inferInstance
        (P.away_quasiFinite hA h a) where
  toFun x := (P.awayModuleIso hA hB h a).inv
    (LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
      (P.module hA hB h) x)
  map_add' := awayRestriction_map_add P hA hB h a
  map_smul' := awayRestriction_map_smul P hA hB h a

/-- After `awayModuleIso`, canonical principal-open restriction is the usual map into
the localized module. -/
theorem awayRestriction_awayModuleIso {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    (P.awayModuleIso hA hB h a).hom (P.awayRestriction hA hB h a x) =
      LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
        (P.module hA hB h) x := by
  exact (P.awayModuleIso hA hB h a).toLinearEquiv.apply_symm_apply _

/-- After localizing the target at the image of `a`, changing the base to `A[a⁻¹]`
is invertible. Both maps are composed from the explicit localization comparisons. -/
noncomputable def awayBaseChangeIso {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    P.awayTargetModule hA hB h (phi.hom a) ≅
      (P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a) :=
  (P.awayTargetModuleIso hA hB h (phi.hom a)).symm ≪≫
    (P.awayModuleIso hA hB h a).symm

/-- The fixed base-change isomorphism intertwines the target-only and simultaneous
principal restriction maps. -/
theorem awayBaseChangeIso_restriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    (P.awayBaseChangeIso hA hB h a).hom
        (P.awayTargetRestriction hA hB h (phi.hom a) x) =
      P.awayRestriction hA hB h a x := by
  change (P.awayModuleIso hA hB h a).inv
    ((P.awayTargetModuleIso hA hB h (phi.hom a)).inv
      (P.awayTargetRestriction hA hB h (phi.hom a) x)) = _
  rw [awayTargetRestriction_awayTargetModuleIso]
  rfl

/-- The inverse base comparison recovers target-only restriction. -/
theorem awayBaseChangeIso_inv_restriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    (P.awayBaseChangeIso hA hB h a).inv (P.awayRestriction hA hB h a x) =
      P.awayTargetRestriction hA hB h (phi.hom a) x := by
  rw [← awayBaseChangeIso_restriction P hA hB h a x]
  exact (P.awayBaseChangeIso hA hB h a).toLinearEquiv.symm_apply_apply _

/-- Transporting an affine section identification through principal restriction gives the
canonical semilinear map to the localized presentation. -/
noncomputable def awaySectionRestriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) {M : ModuleCat B}
    (e : M ≅ P.module hA hB h) :
    M →ₛₗ[algebraMap B (Localization.Away (phi.hom a))]
      (P.away hA a).module inferInstance inferInstance
        (P.away_quasiFinite hA h a) :=
  (P.awayRestriction hA hB h a).comp e.hom.hom

/-- Under `awayModuleIso`, affine section restriction is the localization of the original
affine identification. -/
theorem awaySectionRestriction_awayModuleIso
    {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) {M : ModuleCat B}
    (e : M ≅ P.module hA hB h) (x : M) :
    (P.awayModuleIso hA hB h a).hom
        (P.awaySectionRestriction hA hB h a e x) =
      LocalizedModule.mkLinearMap (Submonoid.powers (phi.hom a))
        (P.module hA hB h) (e.hom x) := by
  exact awayRestriction_awayModuleIso P hA hB h a (e.hom x)

/-- The underlying ring homomorphism of an explicitly based refinement. -/
def refinementRingHom {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra) :
    P.finiteModel →+* Q.finiteModel :=
  @AlgHom.toRingHom A P.finiteModel Q.finiteModel _ _ _
    P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra i

/-- The composite of two explicitly based refinements. -/
def refinementComp {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P₀ P₁ P₂ : Presentation phi)
    (i₀₁ : @AlgHom A P₀.finiteModel P₁.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra)
    (i₁₂ : @AlgHom A P₁.finiteModel P₂.finiteModel _ _ _
      P₁.toFinite.hom.toAlgebra P₂.toFinite.hom.toAlgebra) :
    @AlgHom A P₀.finiteModel P₂.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₂.toFinite.hom.toAlgebra :=
  @AlgHom.comp A P₀.finiteModel P₁.finiteModel P₂.finiteModel _ _ _ _
    P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra
    P₂.toFinite.hom.toAlgebra i₁₂ i₀₁

section FixedComparison

variable {A B : CommRingCat.{u}} {phi : A ⟶ B}

/-- The tensor product of two finite models, with its two prescribed maps to the target.
This is a common refinement, rather than a selected witness of existence. -/
def tensorTarget (P Q : Presentation phi) :
    letI := P.toFinite.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    (P.finiteModel ⊗[A] Q.finiteModel) →+* B := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := phi.hom.toAlgebra
  exact (Algebra.TensorProduct.lift
    ⟨P.toTarget.hom, fun a ↦ congrArg (fun k : A ⟶ B ↦ k.hom a) P.fac⟩
    ⟨Q.toTarget.hom, fun a ↦ congrArg (fun k : A ⟶ B ↦ k.hom a) Q.fac⟩
    (fun _ _ ↦ mul_comm _ _)).toRingHom

/-- The base map into the image of the tensor-model map. Taking the image is essential:
the diagonal into the full tensor product need not be open for a ramified finite map. -/
def tensorBase (P Q : Presentation phi) :
    A →+* (tensorTarget P Q).range := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  exact (tensorTarget P Q).rangeRestrict.comp
    (algebraMap A (P.finiteModel ⊗[A] Q.finiteModel))

/-- The image of the tensor model is finite, as a quotient of a finite module. -/
theorem tensor_finite (P Q : Presentation phi) :
    @Module.Finite A (tensorTarget P Q).range _ _ (tensorBase P Q).toAlgebra.toModule := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := P.finite
  letI := Q.finite
  letI := (tensorBase P Q).toAlgebra
  let F : P.finiteModel ⊗[A] Q.finiteModel →ₐ[A] (tensorTarget P Q).range :=
    { (tensorTarget P Q).rangeRestrict with commutes' := fun _ ↦ rfl }
  exact Module.Finite.of_surjective F.toLinearMap (tensorTarget P Q).rangeRestrict_surjective

/-- The image model restricts to the given open subscheme. -/
theorem tensor_openImmersion (P Q : Presentation phi) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (tensorTarget P Q).range.subtype)) := by
  let f := Spec.map (CommRingCat.ofHom (tensorTarget P Q).range.subtype)
  let i : P.finiteModel ⟶ CommRingCat.of (tensorTarget P Q).range := by
    letI := P.toFinite.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    exact CommRingCat.ofHom ((tensorTarget P Q).rangeRestrict.comp
      (Algebra.TensorProduct.includeLeft (R := A) (A := P.finiteModel)
        (B := Q.finiteModel) (S := A)).toRingHom)
  have hi : i ≫ CommRingCat.ofHom (tensorTarget P Q).range.subtype = P.toTarget := by
    letI := P.toFinite.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    ext x
    change tensorTarget P Q (x ⊗ₜ[A] (1 : Q.finiteModel)) = _
    simp [tensorTarget]
  haveI : IsOpenImmersion (f ≫ Spec.map i) := by
    simpa only [f, ← Spec.map_comp, hi] using P.openImmersion
  haveI : IsImmersion f := IsImmersion.of_comp f (Spec.map i)
  exact ImageRefinement.open_of_injective_immersion _ Subtype.val_injective

/-- The image model factors the original homomorphism. -/
theorem tensor_fac (P Q : Presentation phi) :
    CommRingCat.ofHom (tensorBase P Q) ≫
      CommRingCat.ofHom (tensorTarget P Q).range.subtype = phi  := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  ext x
  change tensorTarget P Q (algebraMap A P.finiteModel x ⊗ₜ[A] (1 : Q.finiteModel)) = _
  simp [tensorTarget]
  rfl

/-- The specified common refinement: the image of the tensor-model map in the target. -/
def tensor (P Q : Presentation phi) : Presentation phi where
  finiteModel := CommRingCat.of (tensorTarget P Q).range
  toFinite := CommRingCat.ofHom (tensorBase P Q)
  toTarget := CommRingCat.ofHom (tensorTarget P Q).range.subtype
  fac := tensor_fac P Q
  finite := tensor_finite P Q
  openImmersion := tensor_openImmersion P Q

/-- The first inclusion into the common image refinement. -/
def tensorLeft (P Q : Presentation phi) :
    @AlgHom A P.finiteModel (tensor P Q).finiteModel _ _ _
      P.toFinite.hom.toAlgebra (tensor P Q).toFinite.hom.toAlgebra := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := (tensor P Q).toFinite.hom.toAlgebra
  exact
    { (tensorTarget P Q).rangeRestrict.comp
        (Algebra.TensorProduct.includeLeft (R := A) (A := P.finiteModel)
          (B := Q.finiteModel) (S := A)).toRingHom with
      commutes' := fun r ↦ rfl }

/-- The second inclusion into the common image refinement. -/
def tensorRight (P Q : Presentation phi) :
    @AlgHom A Q.finiteModel (tensor P Q).finiteModel _ _ _
      Q.toFinite.hom.toAlgebra (tensor P Q).toFinite.hom.toAlgebra := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := (tensor P Q).toFinite.hom.toAlgebra
  exact
    { (tensorTarget P Q).rangeRestrict.comp
        (Algebra.TensorProduct.includeRight (R := A) (A := P.finiteModel)
          (B := Q.finiteModel)).toRingHom with
      commutes' := fun r ↦
        congrArg (tensorTarget P Q).rangeRestrict
          ((Algebra.TensorProduct.includeRight (R := A) (A := P.finiteModel)
            (B := Q.finiteModel)).commutes r) }

/-- The first inclusion commutes with the prescribed map to the target. -/
theorem tensorLeft_triangle (P Q : Presentation phi) :
    (tensor P Q).toTarget.hom.comp
      (refinementRingHom P (tensor P Q) (tensorLeft P Q)) = P.toTarget.hom  := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  ext x
  change tensorTarget P Q (x ⊗ₜ[A] (1 : Q.finiteModel)) = _
  simp [tensorTarget]

/-- The second inclusion commutes with the prescribed map to the target. -/
theorem tensorRight_triangle (P Q : Presentation phi) :
    (tensor P Q).toTarget.hom.comp
      (refinementRingHom Q (tensor P Q) (tensorRight P Q)) = Q.toTarget.hom  := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  ext x
  change tensorTarget P Q ((1 : P.finiteModel) ⊗ₜ[A] x) = _
  simp [tensorTarget]

/-- The common model is an actual subring of the target. -/
theorem tensorTarget_range_subtype_injective (P Q : Presentation phi) :
    Function.Injective (tensor P Q).toTarget.hom := Subtype.val_injective

/-- Canonical comparison of any two presentations using their specified tensor refinement.
Only unique inverses of the two restriction-of-functionals maps are used. -/
noncomputable def canonicalIso (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    P.module hA hB h ≅ Q.module hA hB h :=
  @RelativeDualizingModule.commonRefinementIso A P.finiteModel Q.finiteModel
    (tensor P Q).finiteModel B _ _ _ _ _ hA hB
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra P.isScalarTower
    Q.toFinite.hom.toAlgebra Q.toTarget.hom.toAlgebra Q.isScalarTower
    (tensor P Q).toFinite.hom.toAlgebra (tensor P Q).toTarget.hom.toAlgebra
    (tensor P Q).isScalarTower (P.quasiFinite h) P.finite Q.finite (tensor P Q).finite
    P.openImmersion Q.openImmersion (tensor P Q).openImmersion
    (tensorTarget_range_subtype_injective P Q) (tensorLeft P Q) (tensorRight P Q)
    (tensorLeft_triangle P Q) (tensorRight_triangle P Q)

/-- The two inclusions into the self-image model have the same underlying map. -/
theorem tensorLeft_self (P : Presentation phi) : tensorLeft P P = tensorRight P P := by
  letI := P.toFinite.hom.toAlgebra
  letI := (P.tensor P).toFinite.hom.toAlgebra
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  change tensorTarget P P (x ⊗ₜ[A] (1 : P.finiteModel)) =
    tensorTarget P P ((1 : P.finiteModel) ⊗ₜ[A] x)
  letI := P.toFinite.hom.toAlgebra
  simp [tensorTarget]

/-- The specified canonical comparison with the same presentation is the identity. -/
@[simp] theorem canonicalIso_refl (P : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    P.canonicalIso P hA hB h = Iso.refl _ := by
  simp [canonicalIso, RelativeDualizingModule.commonRefinementIso, tensorLeft_self]
  rfl

/-- The fixed comparison can be computed using any explicit common finite/open model. -/
theorem canonicalIso_eq_commonRefinement (P Q R : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hRinj : Function.Injective R.toTarget.hom)
    (i : @AlgHom A P.finiteModel R.finiteModel _ _ _
      P.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra)
    (j : @AlgHom A Q.finiteModel R.finiteModel _ _ _
      Q.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra)
    (hi : R.toTarget.hom.comp (refinementRingHom P R i) = P.toTarget.hom)
    (hj : R.toTarget.hom.comp (refinementRingHom Q R j) = Q.toTarget.hom) :
    P.canonicalIso Q hA hB h =
      @RelativeDualizingModule.commonRefinementIso A P.finiteModel Q.finiteModel
        R.finiteModel B _ _ _ _ _ hA hB
        P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra P.isScalarTower
        Q.toFinite.hom.toAlgebra Q.toTarget.hom.toAlgebra Q.isScalarTower
        R.toFinite.hom.toAlgebra R.toTarget.hom.toAlgebra R.isScalarTower
        (P.quasiFinite h) P.finite Q.finite R.finite
        P.openImmersion Q.openImmersion R.openImmersion hRinj i j hi hj := by
  exact @RelativeDualizingModule.commonRefinementIso_independent A P.finiteModel Q.finiteModel
    (tensor P Q).finiteModel R.finiteModel B _ _ _ _ _ _ hA hB
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra P.isScalarTower
    Q.toFinite.hom.toAlgebra Q.toTarget.hom.toAlgebra Q.isScalarTower
    (tensor P Q).toFinite.hom.toAlgebra (tensor P Q).toTarget.hom.toAlgebra
    (tensor P Q).isScalarTower R.toFinite.hom.toAlgebra R.toTarget.hom.toAlgebra
    R.isScalarTower (P.quasiFinite h) P.finite Q.finite (tensor P Q).finite R.finite
    P.openImmersion Q.openImmersion (tensor P Q).openImmersion R.openImmersion
    (tensorTarget_range_subtype_injective P Q) hRinj
    (tensorLeft P Q) (tensorRight P Q) i j
    (tensorLeft_triangle P Q) (tensorRight_triangle P Q) hi hj

/-- The fixed common-refinement identifications satisfy the cocycle formula. -/
theorem canonicalIso_trans (P Q T : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    P.canonicalIso Q hA hB h ≪≫ Q.canonicalIso T hA hB h =
      P.canonicalIso T hA hB h := by
  let S := P.tensor Q
  let R := S.tensor T
  let i := refinementComp P S R (P.tensorLeft Q) (S.tensorLeft T)
  let j := refinementComp Q S R (P.tensorRight Q) (S.tensorLeft T)
  let k := S.tensorRight T
  have hi : R.toTarget.hom.comp (refinementRingHom P R i) = P.toTarget.hom := by
    change (R.toTarget.hom.comp (refinementRingHom S R (S.tensorLeft T))).comp
      (refinementRingHom P S (P.tensorLeft Q)) = _
    rw [tensorLeft_triangle, tensorLeft_triangle]
  have hj : R.toTarget.hom.comp (refinementRingHom Q R j) = Q.toTarget.hom := by
    change (R.toTarget.hom.comp (refinementRingHom S R (S.tensorLeft T))).comp
      (refinementRingHom Q S (P.tensorRight Q)) = _
    rw [tensorLeft_triangle, tensorRight_triangle]
  have hk : R.toTarget.hom.comp (refinementRingHom T R k) = T.toTarget.hom :=
    tensorRight_triangle S T
  rw [canonicalIso_eq_commonRefinement P Q R hA hB h
      (tensorTarget_range_subtype_injective S T) i j hi hj,
    canonicalIso_eq_commonRefinement Q T R hA hB h
      (tensorTarget_range_subtype_injective S T) j k hj hk,
    canonicalIso_eq_commonRefinement P T R hA hB h
      (tensorTarget_range_subtype_injective S T) i k hi hk]
  exact @RelativeDualizingModule.commonRefinementIso_cocycle A P.finiteModel Q.finiteModel
    T.finiteModel R.finiteModel B _ _ _ _ _ _ hA hB
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra P.isScalarTower
    Q.toFinite.hom.toAlgebra Q.toTarget.hom.toAlgebra Q.isScalarTower
    T.toFinite.hom.toAlgebra T.toTarget.hom.toAlgebra T.isScalarTower
    R.toFinite.hom.toAlgebra R.toTarget.hom.toAlgebra R.isScalarTower
    (P.quasiFinite h) P.finite Q.finite T.finite R.finite
    P.openImmersion Q.openImmersion T.openImmersion R.openImmersion
    (tensorTarget_range_subtype_injective S T) i j k hi hj hk

/-- The canonical morphism of relative dualizing modules induced contravariantly by a
refinement of finite/open presentations. -/
def comparison {A B : CommRingCat.{u}} {phi : A ⟶ B} (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (htriangle : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    Q.module hA hB h ⟶ P.module hA hB h :=
  (Q.canonicalIso P hA hB h).hom

/-- The general comparison is the forward arrow of the fixed canonical isomorphism. -/
instance comparison_isIso (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    IsIso (P.comparison Q hA hB h i hi) :=
  inferInstanceAs (IsIso (Q.canonicalIso P hA hB h).hom)

/-- Comparison morphisms compose contravariantly along successive refinements. -/
theorem comparison_comp {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P₀ P₁ P₂ : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i₀₁ : @AlgHom A P₀.finiteModel P₁.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra)
    (i₁₂ : @AlgHom A P₁.finiteModel P₂.finiteModel _ _ _
      P₁.toFinite.hom.toAlgebra P₂.toFinite.hom.toAlgebra)
    (htriangle₀₁ : P₁.toTarget.hom.comp (refinementRingHom P₀ P₁ i₀₁) =
      P₀.toTarget.hom)
    (htriangle₁₂ : P₂.toTarget.hom.comp (refinementRingHom P₁ P₂ i₁₂) =
      P₁.toTarget.hom)
    (htriangle₀₂ : P₂.toTarget.hom.comp
      (refinementRingHom P₀ P₂ (refinementComp P₀ P₁ P₂ i₀₁ i₁₂)) =
      P₀.toTarget.hom) :
    comparison P₀ P₂ hA hB h (refinementComp P₀ P₁ P₂ i₀₁ i₁₂) htriangle₀₂ =
      comparison P₁ P₂ hA hB h i₁₂ htriangle₁₂ ≫
        comparison P₀ P₁ hA hB h i₀₁ htriangle₀₁ := by
  exact (congrArg Iso.hom (canonicalIso_trans P₂ P₁ P₀ hA hB h)).symm

/-- Every specified common refinement gives the canonical comparison triangle. -/
theorem comparison_canonicalIso (P Q R : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel R.finiteModel _ _ _
      P.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra)
    (j : @AlgHom A Q.finiteModel R.finiteModel _ _ _
      Q.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra)
    (hi : R.toTarget.hom.comp (refinementRingHom P R i) = P.toTarget.hom)
    (hj : R.toTarget.hom.comp (refinementRingHom Q R j) = Q.toTarget.hom) :
    P.comparison R hA hB h i hi ≫ (P.canonicalIso Q hA hB h).hom =
      Q.comparison R hA hB h j hj := by
  exact congrArg Iso.hom (canonicalIso_trans R P Q hA hB h)

/-- The identity refinement gives the identity comparison map. -/
theorem comparison_refl (P : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) :
    P.comparison P hA hB h
      (@AlgHom.id A P.finiteModel _ _ P.toFinite.hom.toAlgebra) (by rfl) =
        𝟙 (P.module hA hB h) := by
  exact congrArg Iso.hom (canonicalIso_refl P hA hB h)

/-- The general comparison has the prescribed direction of the canonical isomorphism. -/
theorem canonicalIso_of_refinement (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    (Q.canonicalIso P hA hB h).hom = P.comparison Q hA hB h i hi := rfl

/-- For an embedded source model, the general comparison is the raw restriction map. -/
theorem comparison_eq_raw (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hQinj : Function.Injective Q.toTarget.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    P.comparison Q hA hB h i hi =
      @RelativeDualizingModule.comparison A P.finiteModel Q.finiteModel B _ _ _ _ hA hB
        P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra phi.hom.toAlgebra P.isScalarTower
        Q.toFinite.hom.toAlgebra Q.toTarget.hom.toAlgebra Q.isScalarTower
        (P.quasiFinite h) P.finite Q.finite P.openImmersion Q.openImmersion hQinj i hi := by
  change (Q.canonicalIso P hA hB h).hom = _
  rw [canonicalIso_eq_commonRefinement Q P Q hA hB h hQinj
    (@AlgHom.id A Q.finiteModel _ _ Q.toFinite.hom.toAlgebra) i (by rfl) hi]
  simp only [RelativeDualizingModule.commonRefinementIso,
    RelativeDualizingModule.comparisonIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    RelativeDualizingModule.comparison_id]
  simp

/-- For an embedded source model, comparison restricts functionals on pure tensors. -/
theorem comparison_tmul (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hQinj : Function.Injective Q.toTarget.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    letI := Q.toTarget.hom.toAlgebra
    ∀ (l : Module.Dual A Q.finiteModel) (b : B),
      P.comparison Q hA hB h i hi (l ⊗ₜ[Q.finiteModel] b) =
        (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] b := by
  intros l b
  rw [comparison_eq_raw P Q hA hB h hQinj i hi]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A balanced restriction of functionals computes the canonical comparison.
The balance condition is a property of the explicit formula, not extra comparison data. -/
theorem comparison_tmul_of_balanced (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (hbalance :
      letI := P.toFinite.hom.toAlgebra
      letI := P.toTarget.hom.toAlgebra
      letI := Q.toFinite.hom.toAlgebra
      letI := Q.toTarget.hom.toAlgebra
      ∀ (c : Q.finiteModel) (l : Module.Dual A Q.finiteModel) (b : B),
        ((c • l).comp i.toLinearMap) ⊗ₜ[P.finiteModel] b =
          (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] (c • b)) :
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    letI := Q.toTarget.hom.toAlgebra
    ∀ (l : Module.Dual A Q.finiteModel) (b : B),
      P.comparison Q hA hB h i hi (l ⊗ₜ[Q.finiteModel] b) =
        (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] b := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  let F : Module.Dual A Q.finiteModel →+ (B →+ (Module.Dual A P.finiteModel ⊗[P.finiteModel] B)) :=
    { toFun := fun l ↦
        { toFun := fun b ↦ (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] b
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext b; simp
      map_add' := by intros; ext b; simp [LinearMap.add_comp, TensorProduct.add_tmul] }
  have balance (c : Q.finiteModel) (l : Module.Dual A Q.finiteModel) (b : B) :
      F (c • l) b = F l (c • b) := by
    exact hbalance c l b
  let G := TensorProduct.liftAddHom F balance
  let r : Q.module hA hB h ⟶ P.module hA hB h := ModuleCat.ofHom
    { toFun := G
      map_add' := G.map_add
      map_smul' := by
        intro b x
        dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
          Algebra.DualModule.of, ModuleCat.of] at *
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul l y => rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  let T := P.tensor Q
  letI := T.toFinite.hom.toAlgebra
  letI := T.toTarget.hom.toAlgebra
  have htri : Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q) ≫ r =
      P.comparison T hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q) := by
    apply ModuleCat.hom_ext
    ext x
    dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
      Algebra.DualModule.of, ModuleCat.of] at x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul l b =>
        rw [ModuleCat.hom_comp, LinearMap.comp_apply,
          comparison_tmul Q T hA hB h (tensorTarget_range_subtype_injective P Q),
          comparison_tmul P T hA hB h (tensorTarget_range_subtype_injective P Q)]
        change ((l.comp (P.tensorRight Q).toLinearMap).comp i.toLinearMap) ⊗ₜ[P.finiteModel] b =
          (l.comp (P.tensorLeft Q).toLinearMap) ⊗ₜ[P.finiteModel] b
        congr 1
        apply DFunLike.ext
        intro c
        change l ((P.tensorRight Q) (i c)) = l ((P.tensorLeft Q) c)
        apply congrArg l
        apply tensorTarget_range_subtype_injective P Q
        have hR := congrArg (fun f : Q.finiteModel →+* B ↦ f (i c))
          (P.tensorRight_triangle Q)
        have hL := congrArg (fun f : P.finiteModel →+* B ↦ f c)
          (P.tensorLeft_triangle Q)
        exact hR.trans ((congrArg (fun f : P.finiteModel →+* B ↦ f c) hi).trans hL.symm)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : r = P.comparison Q hA hB h i hi := by
    apply (cancel_epi (Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q))).mp
    exact htri.trans (comparison_canonicalIso Q P T hA hB h
      (P.tensorRight Q) (P.tensorLeft Q)
      (P.tensorRight_triangle Q) (P.tensorLeft_triangle Q)).symm
  intros l b
  rw [← hr]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A surjective refinement also permits restriction of functionals on pure tensors.
This includes isomorphic presentations, without assuming their maps to the target injective. -/
theorem comparison_tmul_of_surjective (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (hsurj : Function.Surjective i) :
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    letI := Q.toTarget.hom.toAlgebra
    ∀ (l : Module.Dual A Q.finiteModel) (b : B),
      P.comparison Q hA hB h i hi (l ⊗ₜ[Q.finiteModel] b) =
        (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] b := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  let F : Module.Dual A Q.finiteModel →+ (B →+ (Module.Dual A P.finiteModel ⊗[P.finiteModel] B)) :=
    { toFun := fun l ↦
        { toFun := fun b ↦ (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] b
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext b; simp
      map_add' := by intros; ext b; simp [LinearMap.add_comp, TensorProduct.add_tmul] }
  have balance (c : Q.finiteModel) (l : Module.Dual A Q.finiteModel) (b : B) :
      F (c • l) b = F l (c • b) := by
    obtain ⟨a, rfl⟩ := hsurj c
    have hl : (i a • l).comp i.toLinearMap = a • (l.comp i.toLinearMap) := by
      ext x
      change l (i a * i x) = l (i (a * x))
      exact congrArg l (map_mul i a x).symm
    change ((i a • l).comp i.toLinearMap) ⊗ₜ[P.finiteModel] b =
      (l.comp i.toLinearMap) ⊗ₜ[P.finiteModel] (i a • b)
    rw [hl, TensorProduct.smul_tmul]
    congr 1
    exact congrArg (fun r : B ↦ r * b) (congrArg (fun f ↦ f a) hi).symm
  let G := TensorProduct.liftAddHom F balance
  let r : Q.module hA hB h ⟶ P.module hA hB h := ModuleCat.ofHom
    { toFun := G
      map_add' := G.map_add
      map_smul' := by
        intro b x
        dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
          Algebra.DualModule.of, ModuleCat.of] at *
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul l y => rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  let T := P.tensor Q
  letI := T.toFinite.hom.toAlgebra
  letI := T.toTarget.hom.toAlgebra
  have htri : Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q) ≫ r =
      P.comparison T hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q) := by
    apply ModuleCat.hom_ext
    ext x
    dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
      Algebra.DualModule.of, ModuleCat.of] at x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul l b =>
        rw [ModuleCat.hom_comp, LinearMap.comp_apply,
          comparison_tmul Q T hA hB h (tensorTarget_range_subtype_injective P Q),
          comparison_tmul P T hA hB h (tensorTarget_range_subtype_injective P Q)]
        change ((l.comp (P.tensorRight Q).toLinearMap).comp i.toLinearMap) ⊗ₜ[P.finiteModel] b =
          (l.comp (P.tensorLeft Q).toLinearMap) ⊗ₜ[P.finiteModel] b
        congr 1
        apply DFunLike.ext
        intro c
        change l ((P.tensorRight Q) (i c)) = l ((P.tensorLeft Q) c)
        apply congrArg l
        apply tensorTarget_range_subtype_injective P Q
        have hR := congrArg (fun f : Q.finiteModel →+* B ↦ f (i c))
          (P.tensorRight_triangle Q)
        have hL := congrArg (fun f : P.finiteModel →+* B ↦ f c)
          (P.tensorLeft_triangle Q)
        exact hR.trans ((congrArg (fun f : P.finiteModel →+* B ↦ f c) hi).trans hL.symm)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : r = P.comparison Q hA hB h i hi := by
    apply (cancel_epi (Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q))).mp
    exact htri.trans (comparison_canonicalIso Q P T hA hB h
      (P.tensorRight Q) (P.tensorLeft Q)
      (P.tensorRight_triangle Q) (P.tensorLeft_triangle Q)).symm
  intros l b
  rw [← hr]
  rfl

/-- A refinement factors through the two prescribed maps into the tensor image.
The equality is in the image model, rather than just after mapping to the target. -/
theorem tensorLeft_eq_tensorRight_comp (P Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    P.tensorLeft Q = refinementComp P Q (P.tensor Q) i (P.tensorRight Q) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := (P.tensor Q).toFinite.hom.toAlgebra
  apply DFunLike.ext
  intro c
  apply tensorTarget_range_subtype_injective P Q
  exact (congrArg (fun f : P.finiteModel →+* B ↦ f c)
    (P.tensorLeft_triangle Q)).trans
    ((congrArg (fun f : P.finiteModel →+* B ↦ f c) hi).symm.trans
      (congrArg (fun f : Q.finiteModel →+* B ↦ f (i c))
        (P.tensorRight_triangle Q)).symm)

/-- If one model refines the other, its map onto the common tensor image is
surjective, even when neither model embeds in the target. -/
theorem tensorRight_surjective_of_refinement (P Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    Function.Surjective (P.tensorRight Q) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := (P.tensor Q).toFinite.hom.toAlgebra
  intro z
  obtain ⟨x, hx⟩ := (tensorTarget P Q).rangeRestrict_surjective z
  suffices ∃ q, P.tensorRight Q q = (tensorTarget P Q).rangeRestrict x by
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq.trans hx⟩
  clear hx z
  induction x using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      apply Subtype.ext
      change tensorTarget P Q ((1 : P.finiteModel) ⊗ₜ[A] (0 : Q.finiteModel)) = tensorTarget P Q 0
      simp
  | tmul p q =>
      refine ⟨i p * q, ?_⟩
      apply tensorTarget_range_subtype_injective P Q
      change (P.tensor Q).toTarget.hom (P.tensorRight Q (i p * q)) =
        tensorTarget P Q (p ⊗ₜ[A] q)
      have ht := congrArg (fun f : Q.finiteModel →+* B ↦ f (i p * q))
        (P.tensorRight_triangle Q)
      apply ht.trans
      have hp := congrArg (fun f : P.finiteModel →+* B ↦ f p) hi
      simpa [tensorTarget, refinementRingHom] using
        congrArg (fun t : B ↦ t * Q.toTarget.hom q) hp
  | add x y hx hy =>
      obtain ⟨q, hq⟩ := hx
      obtain ⟨r, hr⟩ := hy
      refine ⟨q + r, ?_⟩
      calc
        P.tensorRight Q (q + r) = P.tensorRight Q q + P.tensorRight Q r := map_add _ _ _
        _ = (tensorTarget P Q).rangeRestrict x + (tensorTarget P Q).rangeRestrict y :=
          congrArg₂ (fun u v : (P.tensor Q).finiteModel ↦ u + v) hq hr
        _ = (tensorTarget P Q).rangeRestrict (x + y) := (map_add _ _ _).symm

/-- The comparison through the embedded tensor image factors through the
surjective leg supplied by a refinement. -/
theorem comparison_tensor_factor (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    P.comparison (P.tensor Q) hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q) =
      Q.comparison (P.tensor Q) hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q) ≫
        P.comparison Q hA hB h i hi := by
  exact comparison_comp P Q (P.tensor Q) hA hB h i (P.tensorRight Q)
    hi (P.tensorRight_triangle Q)
    (by simpa only [← tensorLeft_eq_tensorRight_comp P Q i hi] using
      P.tensorLeft_triangle Q)

/-- Finite/open models inside the target form a small type. The base map is retained
explicitly so this type needs no globally registered algebra structure. -/
structure SmallModel {A B : CommRingCat.{u}} (phi : A ⟶ B) where
  carrier : Subring B
  base : A →+* carrier
  fac : CommRingCat.ofHom base ≫ CommRingCat.ofHom carrier.subtype = phi
  finite : @Module.Finite A carrier _ _ base.toAlgebra.toModule
  openImmersion : IsOpenImmersion (Spec.map (CommRingCat.ofHom carrier.subtype))

/-- A small model is an ordinary finite/open presentation with its specified maps. -/
def SmallModel.presentation (C : SmallModel phi) : Presentation phi where
  finiteModel := CommRingCat.of C.carrier
  toFinite := CommRingCat.ofHom C.base
  toTarget := CommRingCat.ofHom C.carrier.subtype
  fac := C.fac
  finite := C.finite
  openImmersion := C.openImmersion

/-- An explicit small model associated to a presentation, using the image of its
tensor refinement. No witness of Zariski's main theorem is selected. -/
def smallModel (P : Presentation phi) : SmallModel phi where
  carrier := (tensorTarget P P).range
  base := tensorBase P P
  fac := tensor_fac P P
  finite := tensor_finite P P
  openImmersion := tensor_openImmersion P P

/-- The associated small model is exactly the specified image refinement. -/
@[simp] theorem smallModel_presentation (P : Presentation phi) :
    P.smallModel.presentation = P.tensor P := rfl

end FixedComparison

section FixedRestriction

variable {A B A' B' : CommRingCat.{u}} {phi : A ⟶ B} {psi : A' ⟶ B'}
variable (P : Presentation phi) (a : A ⟶ A') (b : B ⟶ B')
variable (comm : phi ≫ b = a ≫ psi)

/-- The base changed finite model maps to the smaller affine target by the given square. -/
def restrictionTarget :
    letI := P.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    (A' ⊗[A] P.finiteModel) →+* B' := by
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := (a ≫ psi).hom.toAlgebra
  exact (Algebra.TensorProduct.lift
    (⟨psi.hom, fun x ↦ rfl⟩ : A' →ₐ[A] B')
    (⟨(P.toTarget ≫ b).hom, fun x ↦ by
      have h := congrArg (fun k : A ⟶ B' ↦ k.hom x)
        ((Category.assoc P.toFinite P.toTarget b).symm.trans
          ((congrArg (fun k : A ⟶ B ↦ k ≫ b) P.fac).trans comm))
      exact h⟩ : P.finiteModel →ₐ[A] B')
    (fun _ _ ↦ mul_comm _ _)).toRingHom

/-- The base changed finite model is finite over the smaller base. -/
theorem restriction_finite :
    letI := P.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    @Module.Finite A' (A' ⊗[A] P.finiteModel) _ _
      ((algebraMap A' (A' ⊗[A] P.finiteModel)).toAlgebra.toModule) := by
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := P.finite
  convert! Module.Finite.base_change A A' P.finiteModel using 1 <;> first
  | rfl
  | apply Module.ext'
    intro r x
    change algebraMap A' (A' ⊗[A] P.finiteModel) r * x = r • x
    exact (Algebra.smul_def r x).symm

/-- The base changed model factors the smaller section-ring homomorphism. -/
theorem restriction_fac :
    letI := P.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    CommRingCat.ofHom (algebraMap A' (A' ⊗[A] P.finiteModel)) ≫
      CommRingCat.ofHom (restrictionTarget P a b comm) = psi  := by
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  ext x
  simp [restrictionTarget]

/-- An affine open square gives an open immersion into the base changed finite model. -/
theorem restriction_openImmersion
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (restrictionTarget P a b comm))) := by
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  let i := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := A) (A := A')
      (B := P.finiteModel)).toRingHom
  have hp := isPullback_SpecMap_of_isPushout
    (CommRingCat.ofHom (algebraMap A A'))
    (CommRingCat.ofHom (algebraMap A P.finiteModel)) _ _
    (CommRingCat.isPushout_tensorProduct A A' P.finiteModel)
  haveI : IsOpenImmersion (Spec.map i) :=
    MorphismProperty.of_isPullback hp ha
  have ht : i ≫ CommRingCat.ofHom (restrictionTarget P a b comm) =
      P.toTarget ≫ b := by
    ext c
    simp [i, restrictionTarget]
  haveI : IsOpenImmersion (Spec.map (P.toTarget ≫ b)) := by
    letI := P.openImmersion
    letI := hb
    rw [Spec.map_comp]
    infer_instance
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (restrictionTarget P a b comm)) ≫ Spec.map i) := by
    rw [← Spec.map_comp, ht]
    infer_instance
  exact IsOpenImmersion.of_comp _ (Spec.map i)

/-- The finite/open presentation obtained by restricting along an affine open square. -/
def restrict
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    Presentation psi :=
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  { finiteModel := CommRingCat.of (A' ⊗[A] P.finiteModel)
    toFinite := CommRingCat.ofHom (algebraMap A' _)
    toTarget := CommRingCat.ofHom (restrictionTarget P a b comm)
    fac := restriction_fac P a b comm
    finite := restriction_finite P a
    openImmersion := restriction_openImmersion P a b comm ha hb }

/-- Finite-dual base change with the algebra action reconstructed from its ring map.
The scalar formula is unchanged; this only resolves the bundled-presentation action. -/
def baseChangeFunctional (R S C : Type u) [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra R C] :
    Module.Dual R C →+ @Module.Dual S (S ⊗[R] C) _ _
      (algebraMap S (S ⊗[R] C)).toAlgebra.toModule := by
  let F := Module.Dual.baseChange (R := R) (V := C) S
  let g : Module.Dual R C → (S ⊗[R] C) → S := fun l x ↦ F l x
  have h_add (l) (x y : S ⊗[R] C) : g l (x + y) = g l x + g l y :=
    (F l).map_add x y
  have h_smul (l) (r : S) (x : S ⊗[R] C) :
      g l (algebraMap S (S ⊗[R] C) r * x) = r * g l x := by
    simpa only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply] using
      (F l).map_smul r x
  have h_zero (x : S ⊗[R] C) : g 0 x = 0 := LinearMap.congr_fun F.map_zero x
  have h_sum (l k) (x : S ⊗[R] C) : g (l + k) x = g l x + g k x :=
    LinearMap.congr_fun (F.map_add l k) x
  letI := (algebraMap S (S ⊗[R] C)).toAlgebra
  letI : Module S (S ⊗[R] C) := (algebraMap S (S ⊗[R] C)).toAlgebra.toModule
  exact
    { toFun := fun l ↦
        { toFun := g l
          map_add' := h_add l
          map_smul' := fun r x ↦ h_smul l r x }
      map_zero' := by apply LinearMap.ext; intro x; exact h_zero x
      map_add' := fun l k ↦ by apply LinearMap.ext; intro x; exact h_sum l k x }

/-- Finite-dual base change intertwines multiplication on the finite model with
multiplication by its canonical image in the base changed model. -/
theorem baseChangeFunctional_smul (R S C : Type u)
    [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra R C]
    (c : C) (l : Module.Dual R C) :
    letI := (algebraMap S (S ⊗[R] C)).toAlgebra
    baseChangeFunctional R S C (c • l) =
      ((1 : S) ⊗ₜ[R] c) • baseChangeFunctional R S C l := by
  letI := (algebraMap S (S ⊗[R] C)).toAlgebra
  apply DFunLike.ext
  intro x
  change (Module.Dual.baseChange S (c • l)) x =
    (Module.Dual.baseChange S l) (((1 : S) ⊗ₜ[R] c) * x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- Base change of a finite-model functional, tensored with restriction on target rings.
This additive function is defined before any comparison with a chosen smaller model. -/
def restrictTensor
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    letI := P.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    Module.Dual A P.finiteModel →+
      (B →+ (P.restrict a b comm ha hb).module hA' hB' h') := by
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' :=
    (restrictionTarget P a b comm).toAlgebra
  dsimp +instances only [restrict, Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of]
  exact
    { toFun := fun l ↦
        { toFun := fun x ↦ (baseChangeFunctional A A' P.finiteModel l) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom x
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext x; simp
      map_add' := by intros; ext x; simp [TensorProduct.add_tmul] }

/-- The finite-dual base change formula respects the balanced tensor relations. -/
theorem restrictTensor_balanced
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    ∀ (c : P.finiteModel) (l : Algebra.DualModule.of A P.finiteModel) (x : B),
      restrictTensor P a b comm ha hb hA hB hA' hB' h h' (c • l) x =
        restrictTensor P a b comm ha hb hA hB hA' hB' h h' l (c • x) := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' :=
    (restrictionTarget P a b comm).toAlgebra
  intro c l x
  change baseChangeFunctional A A' P.finiteModel (c • l) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom x =
    baseChangeFunctional A A' P.finiteModel l ⊗ₜ[A' ⊗[A] P.finiteModel]
      b.hom (P.toTarget.hom c * x)
  rw [baseChangeFunctional_smul, TensorProduct.smul_tmul]
  congr 1
  change restrictionTarget P a b comm ((1 : A') ⊗ₜ[A] c) * b.hom x = _
  simp [restrictionTarget]

/-- The raw restriction formula on the tensor module. -/
def restrictFunction
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    P.module hA hB h →+ (P.restrict a b comm ha hb).module hA' hB' h' :=
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  TensorProduct.liftAddHom
    (restrictTensor P a b comm ha hb hA hB hA' hB' h h')
    (restrictTensor_balanced P a b comm ha hb hA hB hA' hB' h h')

/-- The raw restriction formula is semilinear for the actual target-ring map. -/
theorem restrictFunction_smul
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (r : B) (x : P.module hA hB h) :
    restrictFunction P a b comm ha hb hA hB hA' hB' h h' (r • x) =
      b.hom r • restrictFunction P a b comm ha hb hA hB hA' hB' h h' x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' :=
    (restrictionTarget P a b comm).toAlgebra
  let F := restrictFunction P a b comm ha hb hA hB hA' hB' h h'
  change F (r • x) = b.hom r • F x
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    DualModule.of, ModuleCat.of] at *
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      change baseChangeFunctional A A' P.finiteModel l ⊗ₜ[A' ⊗[A] P.finiteModel]
        b.hom (r * y) =
        b.hom r • (baseChangeFunctional A A' P.finiteModel l ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y)
      rw [map_mul, TensorProduct.Right.smul_tmul]
      rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Fixed restriction between arbitrary finite/open presentations of an affine open square.
It uses finite-dual base change and the explicit tensor common refinement only. -/
def restriction (Q : Presentation psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    P.module hA hB h →ₛₗ[b.hom] Q.module hA' hB' h' :=
  ((P.restrict a b comm ha hb).canonicalIso Q hA' hB' h').hom.hom.comp
    { toFun := restrictFunction P a b comm ha hb hA hB hA' hB' h h'
      map_add' := (restrictFunction P a b comm ha hb hA hB hA' hB' h h').map_add
      map_smul' := restrictFunction_smul P a b comm ha hb hA hB hA' hB' h h' }

/-- Base change of an explicit refinement of finite models. -/
def restrictRefinement (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    @AlgHom A' (P.restrict a b comm ha hb).finiteModel
      (Q.restrict a b comm ha hb).finiteModel _ _ _
      (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
      (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  let f := Algebra.TensorProduct.map (AlgHom.id A' A') i
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  exact
    { f.toRingHom with
      commutes' := fun s ↦ by
        change f (s ⊗ₜ[A] (1 : P.finiteModel)) = s ⊗ₜ[A] (1 : Q.finiteModel)
        simp [f] }

/-- Base-changed refinements respect the prescribed maps to the smaller target. -/
theorem restrictRefinement_triangle (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    (Q.restrict a b comm ha hb).toTarget.hom.comp
      (refinementRingHom _ _ (P.restrictRefinement a b comm Q i ha hb)) =
        (P.restrict a b comm ha hb).toTarget.hom := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  apply RingHom.ext
  intro x
  change restrictionTarget Q a b comm
    ((Algebra.TensorProduct.map (AlgHom.id A' A') i) x) = restrictionTarget P a b comm x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
      change restrictionTarget Q a b comm (s ⊗ₜ[A] i c) =
        restrictionTarget P a b comm (s ⊗ₜ[A] c)
      have hc := congrArg (fun f : P.finiteModel →+* B ↦ f c) hi
      simpa [restrictionTarget, refinementRingHom] using congrArg (fun z ↦ psi.hom s * b.hom z) hc
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Finite-dual base change commutes with pullback along the explicit
base-changed refinement; no finiteness or injectivity argument is used. -/
theorem baseChangeFunctional_comp_refinement (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    letI := P.toFinite.hom.toAlgebra
    letI := Q.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
    letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
    ∀ (l : Module.Dual A Q.finiteModel),
      baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) =
        (baseChangeFunctional A A' Q.finiteModel l).comp
          (P.restrictRefinement a b comm Q i ha hb).toLinearMap := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  intro l
  apply DFunLike.ext
  intro z
  change (Module.Dual.baseChange A' (l.comp i.toLinearMap)) z =
    (Module.Dual.baseChange A' l) ((Algebra.TensorProduct.map (AlgHom.id A' A') i) z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s c => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Base change preserves a specified surjective refinement. No injectivity of
either target map is required. -/
theorem restrictRefinement_surjective (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hsurj : Function.Surjective i) :
    Function.Surjective (P.restrictRefinement a b comm Q i ha hb) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  exact Algebra.TensorProduct.map_surjective
    (f := AlgHom.id A' A') (g := i) Function.surjective_id hsurj

/-- Every value of the restriction of the tensor image lands in the image of the
restricted tensor image.  The witness is built on tensor generators; no inverse
of either target map is selected. -/
theorem restrictTensor_image_mem (Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    letI : Module A' RP.finiteModel := RP.toFinite.hom.toAlgebra.toModule
    letI : Module A' RQ.finiteModel := RQ.toFinite.hom.toAlgebra.toModule
    ∀ x : R.finiteModel,
      ∃ y : S.finiteModel, S.toTarget.hom y = R.toTarget.hom x := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  letI : Module A' RP.finiteModel := RP.toFinite.hom.toAlgebra.toModule
  letI : Module A' RQ.finiteModel := RQ.toFinite.hom.toAlgebra.toModule
  dsimp
  intro x
  change ∃ y : S.finiteModel, S.toTarget.hom y = R.toTarget.hom x
  induction x using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      simp [R, Presentation.restrict, restrictionTarget]
  | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      refine ⟨u + v, ?_⟩
      calc
        S.toTarget.hom (u + v) = S.toTarget.hom u + S.toTarget.hom v := map_add _ _ _
        _ = R.toTarget.hom x + R.toTarget.hom y := congrArg₂ (· + ·) hu hv
        _ = R.toTarget.hom (x + y) := (map_add _ _ _).symm
  | tmul s t =>
      change ∃ y : S.finiteModel, S.toTarget.hom y =
        restrictionTarget T a b comm (s ⊗ₜ[A] t)
      obtain ⟨z, hz⟩ := t.property
      revert t hz
      induction z using TensorProduct.induction_on with
      | zero =>
          intro t hz
          refine ⟨0, ?_⟩
          change 0 = restrictionTarget T a b comm (s ⊗ₜ[A] t)
          change 0 = psi.hom s * b.hom (t.1 : B)
          rw [← hz]
          simp [tensorTarget]
      | add x y hx hy =>
          intro t hz
          let tx : T.finiteModel := ⟨tensorTarget P Q x, ⟨x, rfl⟩⟩
          let ty : T.finiteModel := ⟨tensorTarget P Q y, ⟨y, rfl⟩⟩
          obtain ⟨ux, hux⟩ := hx tx (by rfl)
          obtain ⟨uy, huy⟩ := hy ty (by rfl)
          have htt : tx + ty = t := by
            apply Subtype.ext
            change tensorTarget P Q x + tensorTarget P Q y = (t.1 : B)
            simpa [tx, ty] using hz
          refine ⟨ux + uy, ?_⟩
          calc
            S.toTarget.hom (ux + uy) = S.toTarget.hom ux + S.toTarget.hom uy := map_add _ _ _
            _ = restrictionTarget T a b comm (s ⊗ₜ[A] tx) +
                restrictionTarget T a b comm (s ⊗ₜ[A] ty) := congrArg₂ (· + ·) hux huy
            _ = restrictionTarget T a b comm (s ⊗ₜ[A] (tx + ty)) := by
              simpa only [TensorProduct.tmul_add, map_add]
            _ = restrictionTarget T a b comm (s ⊗ₜ[A] t) := by rw [htt]
      | tmul p q =>
          intro t hz
          let y : S.finiteModel :=
            ⟨tensorTarget RP RQ
              ((s ⊗ₜ[A] p) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] q)), ⟨_, rfl⟩⟩
          refine ⟨y, ?_⟩
          change S.toTarget.hom y = R.toTarget.hom (s ⊗ₜ[A] t)
          change tensorTarget RP RQ
              ((s ⊗ₜ[A] p) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] q)) =
            restrictionTarget T a b comm (s ⊗ₜ[A] t)
          change tensorTarget RP RQ
              ((s ⊗ₜ[A] p) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] q)) =
            psi.hom s * b.hom (t.1 : B)
          rw [← hz]
          change (restrictionTarget P a b comm (s ⊗ₜ[A] p)) *
              (restrictionTarget Q a b comm ((1 : A') ⊗ₜ[A] q)) =
            psi.hom s * b.hom (tensorTarget P Q (p ⊗ₜ[A] q))
          simp [restrictionTarget, tensorTarget, Algebra.TensorProduct.lift_tmul, mul_assoc]

/-- The explicit comparison from the restricted tensor image to the tensor of
the restricted images.  It is the target map corestricted to the actual range. -/
def restrictTensorComparison (Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    @AlgHom A' R.finiteModel S.finiteModel _ _ _
      R.toFinite.hom.toAlgebra S.toFinite.hom.toAlgebra := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  have hmem : ∀ x : R.finiteModel,
      R.toTarget.hom x ∈ (tensorTarget RP RQ).range := by
    intro x
    obtain ⟨y, hy⟩ := restrictTensor_image_mem P a b comm Q ha hb x
    obtain ⟨z, hz⟩ := y.property
    exact ⟨z, hz.trans hy⟩
  let f := R.toTarget.hom.codRestrict (tensorTarget RP RQ).range hmem
  exact
    { f with
      commutes' := fun s ↦ by
        apply Subtype.ext
        change R.toTarget.hom (R.toFinite.hom s) = S.toTarget.hom (S.toFinite.hom s)
        have hR := congrArg (fun k : A' ⟶ B' ↦ k.hom s) R.fac
        have hS := congrArg (fun k : A' ⟶ B' ↦ k.hom s) S.fac
        exact hR.trans hS.symm }

/-- The corestricted comparison has the prescribed target triangle. -/
theorem restrictTensorComparison_triangle (Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    S.toTarget.hom.comp
        (refinementRingHom R S (restrictTensorComparison P a b comm Q ha hb)) =
      R.toTarget.hom := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  apply RingHom.ext
  intro x
  rfl

/-- The comparison `k` commutes with the first restricted tensor leg. -/
theorem restrictTensorComparison_left (Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    (restrictTensorComparison P a b comm Q ha hb).comp
        (P.restrictRefinement a b comm T (P.tensorLeft Q) ha hb) =
      RP.tensorLeft RQ := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  have hk := congrArg (fun f : R.finiteModel →+* B' ↦
      f ((P.restrictRefinement a b comm T (P.tensorLeft Q) ha hb) x))
    (restrictTensorComparison_triangle P a b comm Q ha hb)
  have hP := congrArg (fun f : RP.finiteModel →+* B' ↦ f x)
    (restrictRefinement_triangle P a b comm T (P.tensorLeft Q)
      (P.tensorLeft_triangle Q) ha hb)
  have hS := congrArg (fun f : RP.finiteModel →+* B' ↦ f x)
    (RP.tensorLeft_triangle RQ)
  exact hk.trans (hP.trans hS.symm)

/-- The comparison `k` commutes with the second restricted tensor leg. -/
theorem restrictTensorComparison_right (Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    (restrictTensorComparison P a b comm Q ha hb).comp
        (Q.restrictRefinement a b comm T (P.tensorRight Q) ha hb) =
      RP.tensorRight RQ := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  have hk := congrArg (fun f : R.finiteModel →+* B' ↦
      f ((Q.restrictRefinement a b comm T (P.tensorRight Q) ha hb) x))
    (restrictTensorComparison_triangle P a b comm Q ha hb)
  have hQ := congrArg (fun f : RQ.finiteModel →+* B' ↦ f x)
    (restrictRefinement_triangle Q a b comm T (P.tensorRight Q)
      (P.tensorRight_triangle Q) ha hb)
  have hS := congrArg (fun f : RQ.finiteModel →+* B' ↦ f x)
    (RP.tensorRight_triangle RQ)
  exact hk.trans (hQ.trans hS.symm)

/-- The corestricted map is surjective.  Surjectivity is inherited from the
restricted second tensor leg, whose target image is generated by that leg. -/
theorem restrictTensorComparison_surjective (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b)) :
    let T := P.tensor Q
    let R := T.restrict a b comm ha hb
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    let S := RP.tensor RQ
    letI := T.toFinite.hom.toAlgebra
    letI := a.hom.toAlgebra
    letI := R.toFinite.hom.toAlgebra
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := S.toFinite.hom.toAlgebra
    Function.Surjective (restrictTensorComparison P a b comm Q ha hb) := by
  let T := P.tensor Q
  let R := T.restrict a b comm ha hb
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  let S := RP.tensor RQ
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := T.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI := S.toFinite.hom.toAlgebra
  let j := P.restrictRefinement a b comm Q i ha hb
  have hj := restrictRefinement_triangle P a b comm Q i hi ha hb
  have hs : Function.Surjective (RP.tensorRight RQ) :=
    tensorRight_surjective_of_refinement RP RQ j hj
  dsimp
  intro z
  obtain ⟨q, hq⟩ := hs z
  refine ⟨(Q.restrictRefinement a b comm T (P.tensorRight Q) ha hb) q, ?_⟩
  have hleg := congrArg (fun f ↦ f q)
    (restrictTensorComparison_right P a b comm Q ha hb)
  rw [← hq]
  exact hleg

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The embedded-model tensor relation survives restriction, even when the restricted
model no longer embeds in the smaller target. -/
theorem restrictRefinement_tensor_relation (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hQinj : Function.Injective Q.toTarget.hom) :
    let RP := P.restrict a b comm ha hb
    let RQ := Q.restrict a b comm ha hb
    letI := RP.toFinite.hom.toAlgebra
    letI := RQ.toFinite.hom.toAlgebra
    letI := RP.toTarget.hom.toAlgebra
    letI := RQ.toTarget.hom.toAlgebra
    letI := (P.restrictRefinement a b comm Q i ha hb).toRingHom.toAlgebra
    ∀ (c : RQ.finiteModel) (y : B'),
      (c ⊗ₜ[RP.finiteModel] y : RQ.finiteModel ⊗[RP.finiteModel] B') =
        1 ⊗ₜ[RP.finiteModel] (c • y) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI := a.hom.toAlgebra
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  letI := RP.toFinite.hom.toAlgebra
  letI := RQ.toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] P.finiteModel) := RP.toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] Q.finiteModel) := RQ.toFinite.hom.toAlgebra
  let j : (A' ⊗[A] P.finiteModel) →ₐ[A'] (A' ⊗[A] Q.finiteModel) :=
    P.restrictRefinement a b comm Q i ha hb
  letI : Algebra (A' ⊗[A] P.finiteModel) B' := (restrictionTarget P a b comm).toAlgebra
  letI : Algebra (A' ⊗[A] Q.finiteModel) B' := (restrictionTarget Q a b comm).toAlgebra
  letI := j.toRingHom.toAlgebra
  letI := i.toRingHom.toAlgebra
  letI : IsScalarTower P.finiteModel Q.finiteModel B :=
    IsScalarTower.of_algebraMap_eq' hi.symm
  letI : IsOpenImmersion (Spec.map P.toTarget) := P.openImmersion
  letI : Module.Flat P.finiteModel B := RingHom.flat_algebraMap_iff.mp
    ((AlgebraicGeometry.Flat.SpecMap_iff (f := P.toTarget)).mp inferInstance)
  haveI : Epi P.toTarget := by
    constructor
    intro Z g k e
    apply Spec.map_injective
    apply (cancel_mono (Spec.map P.toTarget)).mp
    simpa only [← Spec.map_comp] using congrArg Spec.map e
  haveI : Algebra.IsEpi P.finiteModel B := CommRingCat.epi_iff_epi.mp inferInstance
  let σ : P.finiteModel →+* (A' ⊗[A] P.finiteModel) :=
    (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := P.finiteModel)).toRingHom
  let f : Q.finiteModel →ₛₗ[σ] (A' ⊗[A] Q.finiteModel) :=
    { toFun := fun q ↦ (1 : A') ⊗ₜ[A] q
      map_add' := by intros; exact TensorProduct.tmul_add _ _ _
      map_smul' := by
        intro p q
        change (1 : A') ⊗ₜ[A] (i p * q) =
          j (((1 : A') ⊗ₜ[A] p) : (A' ⊗[A] P.finiteModel)) *
            (((1 : A') ⊗ₜ[A] q) : (A' ⊗[A] Q.finiteModel))
        change (1 : A') ⊗ₜ[A] (i p * q) =
          (Algebra.TensorProduct.map (AlgHom.id A' A') i)
            ((1 : A') ⊗ₜ[A] p) * ((1 : A') ⊗ₜ[A] q)
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
  let g : B →ₛₗ[σ] B' :=
    { toFun := b.hom
      map_add' := b.hom.map_add
      map_smul' := by
        intro p y
        change b.hom (P.toTarget.hom p * y) =
          restrictionTarget P a b comm ((1 : A') ⊗ₜ[A] p) * b.hom y
        simp [restrictionTarget] }
  have hq (q : Q.finiteModel) :
      (((1 : A') ⊗ₜ[A] q) ⊗ₜ[(A' ⊗[A] P.finiteModel)] (1 : B') :
        (A' ⊗[A] Q.finiteModel) ⊗[(A' ⊗[A] P.finiteModel)] B') =
        1 ⊗ₜ[(A' ⊗[A] P.finiteModel)] b.hom (Q.toTarget.hom q) := by
    have H := congrArg (_root_.TensorProduct.map f g)
      (RelativeDualizingModule.refinement_tensor_relation P.finiteModel Q.finiteModel B
        hQinj q 1)
    change (((1 : A') ⊗ₜ[A] q) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom 1 :
        (A' ⊗[A] Q.finiteModel) ⊗[A' ⊗[A] P.finiteModel] B') =
      ((1 : A') ⊗ₜ[A] (1 : Q.finiteModel)) ⊗ₜ[A' ⊗[A] P.finiteModel]
        b.hom (Q.toTarget.hom q * 1) at H
    simpa only [map_one, mul_one, ← Algebra.TensorProduct.one_def] using H
  change ∀ (c : (A' ⊗[A] Q.finiteModel)) (y : B'),
    (c ⊗ₜ[(A' ⊗[A] P.finiteModel)] y : (A' ⊗[A] Q.finiteModel) ⊗[(A' ⊗[A] P.finiteModel)] B') =
      1 ⊗ₜ[(A' ⊗[A] P.finiteModel)] (restrictionTarget Q a b comm c * y)
  intro c y
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, add_mul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, hx, hz]
  | tmul s q =>
      have H := congrArg (fun z : (A' ⊗[A] Q.finiteModel) ⊗[(A' ⊗[A] P.finiteModel)] B' ↦
        z * (((s ⊗ₜ[A] (1 : Q.finiteModel)) : (A' ⊗[A] Q.finiteModel)) ⊗ₜ[(A' ⊗[A] P.finiteModel)] y)) (hq q)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at H
      have hs (z : B') :
          ((s ⊗ₜ[A] (1 : Q.finiteModel)) ⊗ₜ[(A' ⊗[A] P.finiteModel)] z :
            (A' ⊗[A] Q.finiteModel) ⊗[(A' ⊗[A] P.finiteModel)] B') =
          1 ⊗ₜ[(A' ⊗[A] P.finiteModel)] (psi.hom s * z) := by
        have K := TensorProduct.smul_tmul (R := A' ⊗[A] P.finiteModel)
          (s ⊗ₜ[A] (1 : P.finiteModel) : A' ⊗[A] P.finiteModel)
          (1 : A' ⊗[A] Q.finiteModel) z
        change (((Algebra.TensorProduct.map (AlgHom.id A' A') i)
          (s ⊗ₜ[A] (1 : P.finiteModel))) * 1) ⊗ₜ[A' ⊗[A] P.finiteModel] z =
          (1 : A' ⊗[A] Q.finiteModel) ⊗ₜ[A' ⊗[A] P.finiteModel]
            (restrictionTarget P a b comm (s ⊗ₜ[A] (1 : P.finiteModel)) * z) at K
        simpa [restrictionTarget] using K
      rw [hs] at H
      simpa [restrictionTarget, mul_assoc, mul_left_comm, mul_comm] using H

set_option backward.isDefEq.respectTransparency false in
/-- Raw finite-dual restriction commutes with restriction of functionals along a
refinement. This is checked on pure tensors in both tensor products. -/
theorem restrictFunction_comparison_of_injective (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hQinj : Function.Injective Q.toTarget.hom)
    (hQinj' : Function.Injective (Q.restrict a b comm ha hb).toTarget.hom)
    (x : Q.module hA hB h) :
    P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x) =
    (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
      (P.restrictRefinement a b comm Q i ha hb)
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  rw [comparison_eq_raw P Q hA hB h hQinj i hi,
    comparison_eq_raw (P.restrict a b comm ha hb) (Q.restrict a b comm ha hb)
      hA' hB' h' hQinj' (P.restrictRefinement a b comm Q i ha hb)
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)]
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] P.finiteModel) :=
    (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] Q.finiteModel) :=
    (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' := (restrictionTarget P a b comm).toAlgebra
  letI : Algebra (A' ⊗[A] Q.finiteModel) B' := (restrictionTarget Q a b comm).toAlgebra
  let j : (A' ⊗[A] P.finiteModel) →ₐ[A'] (A' ⊗[A] Q.finiteModel) :=
    P.restrictRefinement a b comm Q i ha hb
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x ⊢
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      change baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y =
        ((baseChangeFunctional A A' Q.finiteModel l).comp j.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y
      congr 1
      apply DFunLike.ext
      intro z
      change (Module.Dual.baseChange A' (l.comp i.toLinearMap)) z =
        (Module.Dual.baseChange A' l) ((Algebra.TensorProduct.map (AlgHom.id A' A') i) z)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s c => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction is natural along a surjective refinement, including models whose
maps to both the original and restricted targets are noninjective. -/
theorem restrictFunction_comparison_of_surjective (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hsurj : Function.Surjective i)
    (x : Q.module hA hB h) :
    P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x) =
    (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
      (P.restrictRefinement a b comm Q i ha hb)
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] P.finiteModel) :=
    (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] Q.finiteModel) :=
    (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' := (restrictionTarget P a b comm).toAlgebra
  letI : Algebra (A' ⊗[A] Q.finiteModel) B' := (restrictionTarget Q a b comm).toAlgebra
  letI : Module (A' ⊗[A] P.finiteModel)
      (Algebra.DualModule.of A' (P.restrict a b comm ha hb).finiteModel) :=
    Algebra.DualModule.module A' (A' ⊗[A] P.finiteModel)
  letI : Module (A' ⊗[A] Q.finiteModel)
      (Algebra.DualModule.of A' (Q.restrict a b comm ha hb).finiteModel) :=
    Algebra.DualModule.module A' (A' ⊗[A] Q.finiteModel)
  let j : (A' ⊗[A] P.finiteModel) →ₐ[A'] (A' ⊗[A] Q.finiteModel) :=
    P.restrictRefinement a b comm Q i ha hb
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      erw [comparison_tmul_of_surjective P Q hA hB h i hi hsurj]
      change baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y =
        (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
          j (P.restrictRefinement_triangle a b comm Q i hi ha hb)
          (baseChangeFunctional A A' Q.finiteModel l ⊗ₜ[A' ⊗[A] Q.finiteModel] b.hom y)
      erw [comparison_tmul_of_surjective _ _ hA' hB' h' j
        (P.restrictRefinement_triangle a b comm Q i hi ha hb)
        (P.restrictRefinement_surjective a b comm Q i ha hb hsurj)]
      change baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y =
        ((baseChangeFunctional A A' Q.finiteModel l).comp j.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y
      exact congrArg (fun f ↦ f ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y)
        (P.baseChangeFunctional_comp_refinement a b comm Q i ha hb l)
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction is natural when the original source model embeds in the target;
the restricted source model need not embed in the restricted target. -/
theorem restrictFunction_comparison_of_embedded (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hQinj : Function.Injective Q.toTarget.hom)
    (x : Q.module hA hB h) :
    P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x) =
    (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
      (P.restrictRefinement a b comm Q i ha hb)
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  letI := P.toFinite.hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI := (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI := (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] P.finiteModel) :=
    (P.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra A' (A' ⊗[A] Q.finiteModel) :=
    (Q.restrict a b comm ha hb).toFinite.hom.toAlgebra
  letI : Algebra (A' ⊗[A] P.finiteModel) B' := (restrictionTarget P a b comm).toAlgebra
  letI : Algebra (A' ⊗[A] Q.finiteModel) B' := (restrictionTarget Q a b comm).toAlgebra
  letI : Module (A' ⊗[A] P.finiteModel)
      (Algebra.DualModule.of A' (P.restrict a b comm ha hb).finiteModel) :=
    Algebra.DualModule.module A' (A' ⊗[A] P.finiteModel)
  letI : Module (A' ⊗[A] Q.finiteModel)
      (Algebra.DualModule.of A' (Q.restrict a b comm ha hb).finiteModel) :=
    Algebra.DualModule.module A' (A' ⊗[A] Q.finiteModel)
  let j : (A' ⊗[A] P.finiteModel) →ₐ[A'] (A' ⊗[A] Q.finiteModel) :=
    P.restrictRefinement a b comm Q i ha hb
  have hbal (c : (A' ⊗[A] Q.finiteModel))
      (l : Algebra.DualModule.of A' (Q.restrict a b comm ha hb).finiteModel) (y : B') :
      ((c • l).comp j.toLinearMap) ⊗ₜ[(A' ⊗[A] P.finiteModel)] y =
        (l.comp j.toLinearMap) ⊗ₜ[(A' ⊗[A] P.finiteModel)] (c • y) :=
    RelativeDualizingModule.comparison_balanced_of_tensor_relation
      A' (A' ⊗[A] P.finiteModel)
      (A' ⊗[A] Q.finiteModel) B' j
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)
      (P.restrictRefinement_tensor_relation a b comm Q i hi ha hb hQinj) c l y
  have hcalc := comparison_tmul_of_balanced
    (P.restrict a b comm ha hb) (Q.restrict a b comm ha hb) hA' hB' h' j
    (P.restrictRefinement_triangle a b comm Q i hi ha hb) hbal
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      erw [comparison_tmul P Q hA hB h hQinj i hi]
      change baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y =
        (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
          j (P.restrictRefinement_triangle a b comm Q i hi ha hb)
          (baseChangeFunctional A A' Q.finiteModel l ⊗ₜ[A' ⊗[A] Q.finiteModel] b.hom y)
      erw [hcalc]
      change baseChangeFunctional A A' P.finiteModel (l.comp i.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y =
        ((baseChangeFunctional A A' Q.finiteModel l).comp j.toLinearMap) ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y
      exact congrArg (fun f ↦ f ⊗ₜ[A' ⊗[A] P.finiteModel] b.hom y)
        (P.baseChangeFunctional_comp_refinement a b comm Q i ha hb l)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inverse canonical-comparison square for a surjective refinement.
This follows by cancellation from the forward restriction square. -/
theorem restrictFunction_comparison_inv_of_surjective (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hsurj : Function.Surjective i)
    (x : P.module hA hB h) :
    Q.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      ((Q.canonicalIso P hA hB h).inv x) =
    ((Q.restrict a b comm ha hb).canonicalIso (P.restrict a b comm ha hb)
      hA' hB' h').inv
      (P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  let e := Q.canonicalIso P hA hB h
  let e' := (Q.restrict a b comm ha hb).canonicalIso
    (P.restrict a b comm ha hb) hA' hB' h'
  apply e'.toLinearEquiv.injective
  have hf := restrictFunction_comparison_of_surjective P a b comm Q i hi ha hb
    hA hB hA' hB' h h' hsurj (e.inv x)
  change P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
    (e.hom (e.inv x)) = e'.hom
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' (e.inv x)) at hf
  have hx : e.hom (e.inv x) = x := e.toLinearEquiv.apply_symm_apply x
  rw [hx] at hf
  have hx' : e'.hom (e'.inv
      (P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x)) =
      P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x :=
    e'.toLinearEquiv.apply_symm_apply _
  change e'.hom _ = e'.hom (e'.inv _)
  rw [hx']
  exact hf.symm

/-- Naturality of the actual restriction under arbitrary canonical presentation comparison. -/
theorem restrictFunction_comparison (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : Q.module hA hB h) :
    P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x) =
    (P.restrict a b comm ha hb).comparison (Q.restrict a b comm ha hb) hA' hB' h'
      (P.restrictRefinement a b comm Q i ha hb)
      (P.restrictRefinement_triangle a b comm Q i hi ha hb)
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  let T := P.tensor Q
  obtain ⟨z, hz⟩ := (T.canonicalIso Q hA hB h).toLinearEquiv.surjective x
  change Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q) z = x at hz
  rw [← hz]
  have ht := congrArg (fun f : T.module hA hB h ⟶ P.module hA hB h ↦ f z)
    (P.comparison_tensor_factor Q hA hB h i hi)
  change P.comparison T hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q) z =
    P.comparison Q hA hB h i hi
      (Q.comparison T hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q) z) at ht
  rw [← ht,
    restrictFunction_comparison_of_embedded P a b comm T (P.tensorLeft Q)
      (P.tensorLeft_triangle Q) ha hb hA hB hA' hB' h h'
      (tensorTarget_range_subtype_injective P Q),
    restrictFunction_comparison_of_surjective Q a b comm T (P.tensorRight Q)
      (P.tensorRight_triangle Q) ha hb hA hB hA' hB' h h'
      (P.tensorRight_surjective_of_refinement Q i hi)]
  exact (congrArg (fun f ↦ f (T.restrictFunction a b comm ha hb hA hB hA' hB' h h' z))
    (comparison_canonicalIso (Q.restrict a b comm ha hb) (P.restrict a b comm ha hb)
      (T.restrict a b comm ha hb) hA' hB' h'
      (Q.restrictRefinement a b comm T (P.tensorRight Q) ha hb)
      (P.restrictRefinement a b comm T (P.tensorLeft Q) ha hb)
      (Q.restrictRefinement_triangle a b comm T (P.tensorRight Q)
        (P.tensorRight_triangle Q) ha hb)
      (P.restrictRefinement_triangle a b comm T (P.tensorLeft Q)
        (P.tensorLeft_triangle Q) ha hb))).symm

/-- The inverse canonical-comparison square for an arbitrary refinement. -/
theorem restrictFunction_comparison_inv (Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (x : P.module hA hB h) :
    Q.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      ((Q.canonicalIso P hA hB h).inv x) =
    ((Q.restrict a b comm ha hb).canonicalIso (P.restrict a b comm ha hb)
      hA' hB' h').inv
      (P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x) := by
  let e := Q.canonicalIso P hA hB h
  let e' := (Q.restrict a b comm ha hb).canonicalIso
    (P.restrict a b comm ha hb) hA' hB' h'
  apply e'.toLinearEquiv.injective
  have hf := restrictFunction_comparison P a b comm Q i hi ha hb
    hA hB hA' hB' h h' (e.inv x)
  change P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
    (e.hom (e.inv x)) = e'.hom
      (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' (e.inv x)) at hf
  have hx : e.hom (e.inv x) = x := e.toLinearEquiv.apply_symm_apply x
  rw [hx] at hf
  have hx' : e'.hom (e'.inv
      (P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x)) =
      P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x :=
    e'.toLinearEquiv.apply_symm_apply _
  change e'.hom _ = e'.hom (e'.inv _)
  rw [hx']
  exact hf.symm

/-- Changing a larger finite model by a refinement commutes with fixed restriction. -/
theorem restriction_comparison (Q : Presentation phi) (T : Presentation psi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : Q.module hA hB h) :
    P.restriction a b comm T ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x) =
        Q.restriction a b comm T ha hb hA hB hA' hB' h h' x := by
  let RP := P.restrict a b comm ha hb
  let RQ := Q.restrict a b comm ha hb
  have t := canonicalIso_trans RQ RP T hA' hB' h'
  have ht := congrArg Iso.hom t
  rw [Iso.trans_hom, canonicalIso_of_refinement RP RQ hA' hB' h'
    (P.restrictRefinement a b comm Q i ha hb)
    (P.restrictRefinement_triangle a b comm Q i hi ha hb)] at ht
  change (RP.canonicalIso T hA' hB' h').hom
    (P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.comparison Q hA hB h i hi x)) = _
  rw [restrictFunction_comparison]
  exact congrArg (fun f ↦ f (Q.restrictFunction a b comm ha hb hA hB hA' hB' h h' x)) ht

/-- Changing the larger presentation by its canonical identification commutes with
fixed restriction; no module sheaf or chosen affine identification is assumed. -/
theorem restriction_canonicalIso_source (Q : Presentation phi) (T : Presentation psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : P.module hA hB h) :
    Q.restriction a b comm T ha hb hA hB hA' hB' h h'
      ((P.canonicalIso Q hA hB h).hom x) =
        P.restriction a b comm T ha hb hA hB hA' hB' h h' x := by
  let R := P.tensor Q
  have surj : Function.Surjective
      (P.comparison R hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q)).hom :=
    (ConcreteCategory.bijective_of_isIso
      (P.comparison R hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q))).2
  obtain ⟨z, rfl⟩ := surj x
  have triangle := comparison_canonicalIso P Q R hA hB h
    (P.tensorLeft Q) (P.tensorRight Q) (P.tensorLeft_triangle Q) (P.tensorRight_triangle Q)
  change Q.restriction a b comm T ha hb hA hB hA' hB' h h'
    ((P.comparison R hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q) ≫
      (P.canonicalIso Q hA hB h).hom) z) = _
  rw [triangle, restriction_comparison, restriction_comparison]

/-- Changing the smaller finite/open presentation commutes with fixed restriction. -/
theorem restriction_canonicalIso_target (Q Q' : Presentation psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : P.module hA hB h) :
    (Q.canonicalIso Q' hA' hB' h').hom
      (P.restriction a b comm Q ha hb hA hB hA' hB' h h' x) =
        P.restriction a b comm Q' ha hb hA hB hA' hB' h h' x := by
  exact congrArg (fun e ↦ e.hom (P.restrictFunction a b comm ha hb hA hB hA' hB' h h' x))
    (canonicalIso_trans (P.restrict a b comm ha hb) Q Q' hA' hB' h')

end FixedRestriction

set_option backward.isDefEq.respectTransparency false in
/-- Fixed restriction along the identity open square is the identity on the module. -/
theorem restriction_id {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi)
    (ha : IsOpenImmersion (Spec.map (𝟙 A))) (hb : IsOpenImmersion (Spec.map (𝟙 B)))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (x : P.module hA hB h) :
    P.restriction (𝟙 A) (𝟙 B) (by simp) P ha hb hA hB hA hB h h x = x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI : Algebra A A := (𝟙 A : A ⟶ A).hom.toAlgebra
  letI : Module A A := (𝟙 A : A ⟶ A).hom.toAlgebra.toModule
  let R : Presentation phi := P.restrict (𝟙 A) (𝟙 B) (by simp) ha hb
  letI := R.toFinite.hom.toAlgebra
  letI := R.toTarget.hom.toAlgebra
  let i : P.finiteModel →ₐ[A] R.finiteModel :=
    { (Algebra.TensorProduct.includeRight (R := A) (A := A)
        (B := P.finiteModel)).toRingHom with
      commutes' := fun r ↦ by
        change (1 : A) ⊗ₜ[A] P.toFinite.hom r = r ⊗ₜ[A] (1 : P.finiteModel)
        have H : (r • (1 : A)) ⊗ₜ[A] (1 : P.finiteModel) =
            (1 : A) ⊗ₜ[A] (r • (1 : P.finiteModel)) :=
          TensorProduct.smul_tmul (R := A) r (1 : A) (1 : P.finiteModel)
        simpa only [Algebra.smul_def, mul_one, Algebra.algebraMap_self,
          RingHom.algebraMap_toAlgebra, CommRingCat.hom_id, RingHom.id_apply] using H.symm }
  have hi : R.toTarget.hom.comp (refinementRingHom P R i) = P.toTarget.hom := by
    ext c
    change restrictionTarget P (𝟙 A) (𝟙 B) (by simp) ((1 : A) ⊗ₜ[A] c) = P.toTarget.hom c
    simp [restrictionTarget]
  have hsurj : Function.Surjective i := by
    exact Algebra.TensorProduct.includeRight_surjective P.finiteModel
      (fun x ↦ ⟨x, rfl⟩)
  change (R.canonicalIso P hA hB h).hom
    (P.restrictFunction (𝟙 A) (𝟙 B) (by simp) ha hb hA hB hA hB h h x) = x
  rw [canonicalIso_of_refinement P R hA hB h i hi]
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x ⊢
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      change (P.comparison R hA hB h i hi)
        (baseChangeFunctional A A P.finiteModel l ⊗ₜ[R.finiteModel] y) = l ⊗ₜ[P.finiteModel] y
      erw [comparison_tmul_of_surjective P R hA hB h i hi hsurj]
      change ((baseChangeFunctional A A P.finiteModel l).comp i.toLinearMap) ⊗ₜ[P.finiteModel] y =
        l ⊗ₜ[P.finiteModel] y
      congr 1
      apply DFunLike.ext
      intro c
      change (Module.Dual.baseChange A l) ((1 : A) ⊗ₜ[A] c) = l c
      simp
  | add x y hx hy => simp only [map_add, hx, hy]

section RestrictionComposition
variable {A₀ B₀ A₁ B₁ A₂ B₂ : CommRingCat.{u}}
variable {phi₀ : A₀ ⟶ B₀} {phi₁ : A₁ ⟶ B₁} {phi₂ : A₂ ⟶ B₂}
variable (P : Presentation phi₀) (a₀₁ : A₀ ⟶ A₁) (b₀₁ : B₀ ⟶ B₁)
variable (a₁₂ : A₁ ⟶ A₂) (b₁₂ : B₁ ⟶ B₂)
variable (comm₀₁ : phi₀ ≫ b₀₁ = a₀₁ ≫ phi₁)
variable (comm₁₂ : phi₁ ≫ b₁₂ = a₁₂ ≫ phi₂)
variable (comm₀₂ : phi₀ ≫ (b₀₁ ≫ b₁₂) = (a₀₁ ≫ a₁₂) ≫ phi₂)
variable (ha₀₁ : IsOpenImmersion (Spec.map a₀₁)) (hb₀₁ : IsOpenImmersion (Spec.map b₀₁))
variable (ha₁₂ : IsOpenImmersion (Spec.map a₁₂)) (hb₁₂ : IsOpenImmersion (Spec.map b₁₂))
variable (ha₀₂ : IsOpenImmersion (Spec.map (a₀₁ ≫ a₁₂)))
variable (hb₀₂ : IsOpenImmersion (Spec.map (b₀₁ ≫ b₁₂)))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit map from a direct base-changed model to an iterated one. -/
def restrictCompRefinement :
    @AlgHom A₂ (P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂).finiteModel
      ((P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂).finiteModel
      _ _ _
      (P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂).toFinite.hom.toAlgebra
      ((P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂).toFinite.hom.toAlgebra := by
  letI := P.toFinite.hom.toAlgebra
  letI := a₀₁.hom.toAlgebra
  letI := a₁₂.hom.toAlgebra
  letI := (a₀₁ ≫ a₁₂).hom.toAlgebra
  let R := P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁
  letI := R.toFinite.hom.toAlgebra
  letI : Algebra A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra
  letI : Module A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toModule
  letI : SMul A₁ R.finiteModel := R.toFinite.hom.toAlgebra.toSMul
  letI : SMul A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toSMul
  let S := R.restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂
  letI := S.toFinite.hom.toAlgebra
  let D := P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂
  letI := D.toFinite.hom.toAlgebra
  letI : Algebra A₂ (A₂ ⊗[A₀] P.finiteModel) := D.toFinite.hom.toAlgebra
  letI : Module A₂ (A₂ ⊗[A₀] P.finiteModel) := D.toFinite.hom.toAlgebra.toModule
  let F : A₂ →+ (P.finiteModel →+ S.finiteModel) :=
    { toFun := fun s ↦
        { toFun := fun c ↦ s ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c)
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [TensorProduct.add_tmul] }
  have balance (t : A₁) (s : A₂) (n : A₁ ⊗[A₀] P.finiteModel) :
      (t • s) ⊗ₜ[A₁] n = s ⊗ₜ[A₁] (t • n) :=
    Quotient.sound' <| AddConGen.Rel.of _ _ <| TensorProduct.Eqv.of_smul _ _ _
  have balanced (r : A₀) (s : A₂) (c : P.finiteModel) : F (r • s) c = F s (r • c) := by
    change ((a₀₁ ≫ a₁₂).hom r * s) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c) =
      s ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] (P.toFinite.hom r * c))
    have hr : (1 : A₁) ⊗ₜ[A₀] (P.toFinite.hom r * c) =
        (a₀₁.hom r) • ((1 : A₁) ⊗ₜ[A₀] c : R.finiteModel) := by
      rw [Algebra.smul_def]
      change (1 : A₁) ⊗ₜ[A₀] (P.toFinite.hom r * c) =
        ((a₀₁.hom r) ⊗ₜ[A₀] (1 : P.finiteModel)) * ((1 : A₁) ⊗ₜ[A₀] c)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have H : (r • (1 : A₁)) ⊗ₜ[A₀] c = (1 : A₁) ⊗ₜ[A₀] (r • c) :=
        Quotient.sound' <| AddConGen.Rel.of _ _ <| TensorProduct.Eqv.of_smul _ _ _
      simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] using H.symm
    rw [hr]
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      CommRingCat.hom_comp, RingHom.comp_apply] using
        balance (a₀₁.hom r) s ((1 : A₁) ⊗ₜ[A₀] c)
  let G := TensorProduct.liftAddHom F balanced
  have mul (x y : D.finiteModel) : G (x * y) = G x * G y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul s c =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul t d =>
            dsimp +instances only [D, S, R, restrict, CommRingCat.of] at *
            simp only [Algebra.TensorProduct.tmul_mul_tmul]
            change ((s * t) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] (c * d))) =
              (s ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c)) * (t ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] d))
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact
    { toFun := G
      map_zero' := G.map_zero
      map_add' := G.map_add
      map_one' := rfl
      map_mul' := mul
      commutes' := fun s ↦ rfl }
/-- The reassociation map inserts the unit in the intermediate base. -/
theorem restrictCompRefinement_tmul (s : A₂) (c : P.finiteModel) :
    letI := P.toFinite.hom.toAlgebra
    letI := a₀₁.hom.toAlgebra
    letI := a₁₂.hom.toAlgebra
    letI := (a₀₁ ≫ a₁₂).hom.toAlgebra
    letI := (P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).toFinite.hom.toAlgebra
    letI : Algebra A₁ (A₁ ⊗[A₀] P.finiteModel) :=
      (P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).toFinite.hom.toAlgebra
    letI : Module A₁ (A₁ ⊗[A₀] P.finiteModel) :=
      (P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).toFinite.hom.toAlgebra.toModule
    (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂) (s ⊗ₜ[A₀] c) = s ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Direct and iterated base change have the same prescribed map to the final target. -/
theorem restrictCompRefinement_triangle :
    ((P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂).toTarget.hom.comp
      (refinementRingHom _ _ (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)) =
        (P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂).toTarget.hom := by
  letI := P.toFinite.hom.toAlgebra
  letI := a₀₁.hom.toAlgebra
  letI := a₁₂.hom.toAlgebra
  letI := (a₀₁ ≫ a₁₂).hom.toAlgebra
  let R := P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁
  letI := R.toFinite.hom.toAlgebra
  letI : Algebra A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra
  letI : Module A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toModule
  letI : SMul A₁ R.finiteModel := R.toFinite.hom.toAlgebra.toSMul
  letI : SMul A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toSMul
  apply RingHom.ext
  intro z
  change restrictionTarget R a₁₂ b₁₂ comm₁₂ ((P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂) z) =
    restrictionTarget P (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
      rw [restrictCompRefinement_tmul]
      simp [restrictionTarget, R, restrict]
  | add z w hz hw => simp only [map_add, hz, hw]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit reassociation of finite models is surjective. -/
theorem restrictCompRefinement_surjective :
    Function.Surjective (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂
      comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂) := by
  letI := P.toFinite.hom.toAlgebra
  letI := a₀₁.hom.toAlgebra
  letI := a₁₂.hom.toAlgebra
  letI := (a₀₁ ≫ a₁₂).hom.toAlgebra
  let R := P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁
  letI := R.toFinite.hom.toAlgebra
  letI : Algebra A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra
  letI : Module A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toModule
  letI : SMul A₁ R.finiteModel := R.toFinite.hom.toAlgebra.toSMul
  letI : SMul A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toSMul
  let j := P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂
    comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂
  intro z
  change ∃ x, j x = z
  dsimp +instances only [restrict, CommRingCat.of] at z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero j⟩
  | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, hu, hv]⟩
  | tmul s z =>
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
          obtain ⟨u, hu⟩ := hx
          obtain ⟨v, hv⟩ := hy
          exact ⟨u + v, by rw [map_add, hu, hv, TensorProduct.tmul_add]⟩
      | tmul t c =>
          refine ⟨(s * a₁₂.hom t) ⊗ₜ[A₀] c, ?_⟩
          rw [restrictCompRefinement_tmul]
          have H : (t • s) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c) =
              s ⊗ₜ[A₁] (t • ((1 : A₁) ⊗ₜ[A₀] c)) :=
            Quotient.sound' <| AddConGen.Rel.of _ _ <| TensorProduct.Eqv.of_smul _ _ _
          change (a₁₂.hom t * s) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A₀] c) =
            s ⊗ₜ[A₁] (((t ⊗ₜ[A₀] (1 : P.finiteModel))) * ((1 : A₁) ⊗ₜ[A₀] c)) at H
          simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm] using H

set_option backward.isDefEq.respectTransparency false in
/-- Two applications of the raw finite-dual formula agree with direct restriction,
after comparison along the explicit reassociation of finite models. -/
theorem restrictFunction_trans
    (hA₀ : IsNoetherianRing A₀) (hB₀ : IsNoetherianRing B₀)
    (hA₁ : IsNoetherianRing A₁) (hB₁ : IsNoetherianRing B₁)
    (hA₂ : IsNoetherianRing A₂) (hB₂ : IsNoetherianRing B₂)
    (h₀ : RingHom.FiniteType.QuasiFinite phi₀.hom)
    (h₁ : RingHom.FiniteType.QuasiFinite phi₁.hom)
    (h₂ : RingHom.FiniteType.QuasiFinite phi₂.hom) (x : P.module hA₀ hB₀ h₀) :
    (P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂).comparison
      ((P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂)
      hA₂ hB₂ h₂ (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
      (P.restrictCompRefinement_triangle a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
        ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
      ((P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁).restrictFunction a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂
        hA₁ hB₁ hA₂ hB₂ h₁ h₂
        (P.restrictFunction a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁ hA₀ hB₀ hA₁ hB₁ h₀ h₁ x)) =
    P.restrictFunction (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂
      hA₀ hB₀ hA₂ hB₂ h₀ h₂ x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := a₀₁.hom.toAlgebra
  letI := a₁₂.hom.toAlgebra
  letI := (a₀₁ ≫ a₁₂).hom.toAlgebra
  let R := P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁
  letI := R.toFinite.hom.toAlgebra
  letI : Algebra A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra
  letI : Module A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toModule
  letI : SMul A₁ R.finiteModel := R.toFinite.hom.toAlgebra.toSMul
  letI : SMul A₁ (A₁ ⊗[A₀] P.finiteModel) := R.toFinite.hom.toAlgebra.toSMul
  letI := R.toTarget.hom.toAlgebra
  let S := R.restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂
  letI := S.toFinite.hom.toAlgebra
  letI := S.toTarget.hom.toAlgebra
  let D := P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂
  letI := D.toFinite.hom.toAlgebra
  letI : Algebra A₂ (A₂ ⊗[A₀] P.finiteModel) := D.toFinite.hom.toAlgebra
  letI : Module A₂ (A₂ ⊗[A₀] P.finiteModel) := D.toFinite.hom.toAlgebra.toModule
  letI := D.toTarget.hom.toAlgebra
  let j := (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x ⊢
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      let fD : Module.Dual A₂ D.finiteModel := baseChangeFunctional A₀ A₂ P.finiteModel l
      change (D.comparison S hA₂ hB₂ h₂ j
        (P.restrictCompRefinement_triangle a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
          ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂))
          (baseChangeFunctional A₁ A₂ R.finiteModel
            (baseChangeFunctional A₀ A₁ P.finiteModel l) ⊗ₜ[S.finiteModel]
              b₁₂.hom (b₀₁.hom y)) =
        fD ⊗ₜ[D.finiteModel] (b₀₁ ≫ b₁₂).hom y
      erw [comparison_tmul_of_surjective D S hA₂ hB₂ h₂ j
        (P.restrictCompRefinement_triangle a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
          ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
        (P.restrictCompRefinement_surjective a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
          ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)]
      change ((baseChangeFunctional A₁ A₂ R.finiteModel
        (baseChangeFunctional A₀ A₁ P.finiteModel l)).comp j.toLinearMap) ⊗ₜ[D.finiteModel]
          b₁₂.hom (b₀₁.hom y) =
        fD ⊗ₜ[D.finiteModel] (b₀₁ ≫ b₁₂).hom y
      congr 1
      apply DFunLike.ext
      intro z
      change (baseChangeFunctional A₁ A₂ R.finiteModel
        (baseChangeFunctional A₀ A₁ P.finiteModel l)) (j z) =
          (baseChangeFunctional A₀ A₂ P.finiteModel l) z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s c =>
          change a₁₂.hom (a₀₁.hom (l c) * 1) * s = (a₀₁ ≫ a₁₂).hom (l c) * s
          simp
      | add z w hz hw => simp only [map_add, hz, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Fixed restriction composes for successive affine open squares, independently of
the intermediate finite/open presentation. -/
theorem restriction_comp (Q : Presentation phi₁) (T : Presentation phi₂)
    (hA₀ : IsNoetherianRing A₀) (hB₀ : IsNoetherianRing B₀)
    (hA₁ : IsNoetherianRing A₁) (hB₁ : IsNoetherianRing B₁)
    (hA₂ : IsNoetherianRing A₂) (hB₂ : IsNoetherianRing B₂)
    (h₀ : RingHom.FiniteType.QuasiFinite phi₀.hom)
    (h₁ : RingHom.FiniteType.QuasiFinite phi₁.hom)
    (h₂ : RingHom.FiniteType.QuasiFinite phi₂.hom) (x : P.module hA₀ hB₀ h₀) :
    Q.restriction a₁₂ b₁₂ comm₁₂ T ha₁₂ hb₁₂ hA₁ hB₁ hA₂ hB₂ h₁ h₂
      (P.restriction a₀₁ b₀₁ comm₀₁ Q ha₀₁ hb₀₁ hA₀ hB₀ hA₁ hB₁ h₀ h₁ x) =
    P.restriction (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ T ha₀₂ hb₀₂
      hA₀ hB₀ hA₂ hB₂ h₀ h₂ x := by
  let R := P.restrict a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁
  let S := R.restrict a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂
  let D := P.restrict (a₀₁ ≫ a₁₂) (b₀₁ ≫ b₁₂) comm₀₂ ha₀₂ hb₀₂
  change Q.restriction a₁₂ b₁₂ comm₁₂ T ha₁₂ hb₁₂ hA₁ hB₁ hA₂ hB₂ h₁ h₂
    ((R.canonicalIso Q hA₁ hB₁ h₁).hom
      (P.restrictFunction a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁ hA₀ hB₀ hA₁ hB₁ h₀ h₁ x)) = _
  rw [restriction_canonicalIso_source]
  have ht := congrArg Iso.hom (canonicalIso_trans S D T hA₂ hB₂ h₂)
  rw [Iso.trans_hom, canonicalIso_of_refinement D S hA₂ hB₂ h₂ (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
    (P.restrictCompRefinement_triangle a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
      ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)] at ht
  change (S.canonicalIso T hA₂ hB₂ h₂).hom
    (R.restrictFunction a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂ hA₁ hB₁ hA₂ hB₂ h₁ h₂
      (P.restrictFunction a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁ hA₀ hB₀ hA₁ hB₁ h₀ h₁ x)) = _
  rw [← ht]
  change (D.canonicalIso T hA₂ hB₂ h₂).hom
    (D.comparison S hA₂ hB₂ h₂ (P.restrictCompRefinement a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂ ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
      (P.restrictCompRefinement_triangle a₀₁ b₀₁ a₁₂ b₁₂ comm₀₁ comm₁₂ comm₀₂
        ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₀₂ hb₀₂)
      (R.restrictFunction a₁₂ b₁₂ comm₁₂ ha₁₂ hb₁₂ hA₁ hB₁ hA₂ hB₂ h₁ h₂
        (P.restrictFunction a₀₁ b₀₁ comm₀₁ ha₀₁ hb₀₁ hA₀ hB₀ hA₁ hB₁ h₀ h₁ x))) = _
  rw [restrictFunction_trans]
  rfl

end RestrictionComposition

/-- Restriction on elements is unchanged when its two ring maps are replaced by equal maps.
Stating this on elements keeps the codomain independent of the semilinearity homomorphism. -/
theorem restriction_congr
    {A B C D : CommRingCat.{u}} {phi : A ⟶ B} {psi : C ⟶ D}
    (P : Presentation phi) (Q : Presentation psi)
    (a a' : A ⟶ C) (b b' : B ⟶ D) (ea : a = a') (eb : b = b')
    (comm : phi ≫ b = a ≫ psi) (comm' : phi ≫ b' = a' ≫ psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (ha' : IsOpenImmersion (Spec.map a')) (hb' : IsOpenImmersion (Spec.map b'))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hC : IsNoetherianRing C) (hD : IsNoetherianRing D)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : P.module hA hB h) :
    P.restriction a b comm Q ha hb hA hB hC hD h h' x =
      P.restriction a' b' comm' Q ha' hb' hA hB hC hD h h' x := by
  subst a'
  subst b'
  rfl

section TargetRestriction

variable {A B D : CommRingCat.{u}} {phi : A ⟶ B} {psi : A ⟶ D}
variable (P : Presentation phi) (b : B ⟶ D) (comm : phi ≫ b = psi)
variable (hb : IsOpenImmersion (Spec.map b))

/-- Restricting the target keeps the specified finite model and its base map. -/
def targetRestrict : Presentation psi where
  finiteModel := P.finiteModel
  toFinite := P.toFinite
  toTarget := P.toTarget ≫ b
  fac := by rw [← Category.assoc, P.fac, comm]
  finite := P.finite
  openImmersion := by
    letI := P.openImmersion
    letI := hb
    rw [Spec.map_comp]
    infer_instance

/-- The fixed-base restriction map extends the target tensor factor. -/
noncomputable def targetRestriction
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hD : IsNoetherianRing D) (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) :
    P.module hA hB h →ₛₗ[b.hom] (P.targetRestrict b comm hb).module hA hD h' := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := b.hom.toAlgebra
  letI := (P.toTarget ≫ b).hom.toAlgebra
  letI : IsScalarTower P.finiteModel B D := IsScalarTower.of_algebraMap_eq' rfl
  exact
    { toFun := targetTensorMap (C := P.finiteModel) (T := B) (D := D)
        (Module.Dual A P.finiteModel)
      map_add' := (targetTensorMap (C := P.finiteModel) (T := B) (D := D)
        (Module.Dual A P.finiteModel)).map_add
      map_smul' := targetTensorMap_smul (C := P.finiteModel) (T := B) (D := D)
        (Module.Dual A P.finiteModel) }

set_option backward.isDefEq.respectTransparency false in
/-- The affine-square formula agrees with target extension when the base is fixed. -/
theorem restriction_targetRestrict
    (ha : IsOpenImmersion (Spec.map (𝟙 A)))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hD : IsNoetherianRing D) (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (x : P.module hA hB h) :
    P.restriction (𝟙 A) b (by simpa using comm) (P.targetRestrict b comm hb)
      ha hb hA hB hA hD h h' x =
        P.targetRestriction b comm hb hA hB hD h h' x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI : Algebra A A := (𝟙 A : A ⟶ A).hom.toAlgebra
  letI : Module A A := (𝟙 A : A ⟶ A).hom.toAlgebra.toModule
  let Q := P.targetRestrict b comm hb
  let R := P.restrict (𝟙 A) b (by simpa using comm) ha hb
  letI := R.toFinite.hom.toAlgebra
  letI := R.toTarget.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI := (P.toTarget ≫ b).hom.toAlgebra
  letI := Q.toFinite.hom.toAlgebra
  let i : Q.finiteModel →ₐ[A] R.finiteModel :=
    { (Algebra.TensorProduct.includeRight (R := A) (A := A)
        (B := P.finiteModel)).toRingHom with
      commutes' := fun r ↦ by
        change (1 : A) ⊗ₜ[A] P.toFinite.hom r = r ⊗ₜ[A] (1 : P.finiteModel)
        have H := TensorProduct.smul_tmul (R := A) r (1 : A) (1 : P.finiteModel)
        simpa only [Algebra.smul_def, mul_one, Algebra.algebraMap_self,
          RingHom.algebraMap_toAlgebra, CommRingCat.hom_id, RingHom.id_apply] using H.symm }
  have hi : R.toTarget.hom.comp (refinementRingHom Q R i) = Q.toTarget.hom := by
    ext c
    change restrictionTarget P (𝟙 A) b (by simpa using comm) ((1 : A) ⊗ₜ[A] c) = b.hom (P.toTarget.hom c)
    simp [restrictionTarget]
  have hsurj : Function.Surjective i :=
    Algebra.TensorProduct.includeRight_surjective P.finiteModel (fun x ↦ ⟨x, rfl⟩)
  change (R.canonicalIso Q hA hD h').hom
    (P.restrictFunction (𝟙 A) b (by simpa using comm) ha hb hA hB hA hD h h' x) = _
  rw [canonicalIso_of_refinement Q R hA hD h' i hi]
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x ⊢
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      change (Q.comparison R hA hD h' i hi)
        (baseChangeFunctional A A P.finiteModel l ⊗ₜ[R.finiteModel] b.hom y) =
          l ⊗ₜ[P.finiteModel] b.hom y
      erw [comparison_tmul_of_surjective Q R hA hD h' i hi hsurj]
      congr 1
      apply DFunLike.ext
      intro c
      change (Module.Dual.baseChange A l) ((1 : A) ⊗ₜ[A] c) = l c
      simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Localization of target rings localizes the specified target-restriction map. -/
theorem targetRestriction_isLocalized
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hD : IsNoetherianRing D) (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom) (S : Submonoid B) :
    letI := b.hom.toAlgebra
    letI := Module.compHom ((P.targetRestrict b comm hb).module hA hD h') b.hom
    ∀ [IsLocalization S D], IsLocalizedModule S
      { toFun := P.targetRestriction b comm hb hA hB hD h h'
        map_add' := (P.targetRestriction b comm hb hA hB hD h h').map_add
        map_smul' := (P.targetRestriction b comm hb hA hB hD h h').map_smulₛₗ } := by
  letI := b.hom.toAlgebra
  letI := Module.compHom ((P.targetRestrict b comm hb).module hA hD h') b.hom
  intro hloc
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := (P.toTarget ≫ b).hom.toAlgebra
  letI : IsScalarTower P.finiteModel B D := IsScalarTower.of_algebraMap_eq' rfl
  exact targetTensorMap_isLocalized (C := P.finiteModel) (T := B) (D := D)
    (Module.Dual A P.finiteModel) S

end TargetRestriction

set_option backward.isDefEq.respectTransparency false in
/-- Fixed restriction to the principal target localization agrees with canonical
target restriction after the specified equality of module objects. -/
theorem restriction_awayTarget {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (ha : IsOpenImmersion (Spec.map (𝟙 A)))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B)
    (x : P.module hA hB h) :
    (eqToHom (P.awayTargetModule_eq hA hB h b)).hom
      (P.restriction (𝟙 A)
        (CommRingCat.ofHom (algebraMap B (Localization.Away b)))
        (by ext a; rfl) (P.awayTarget b) ha inferInstance
        hA hB hA inferInstance h (P.awayTarget_quasiFinite hA hB h b) x) =
      P.awayTargetRestriction hA hB h b x := by
  let j : B ⟶ CommRingCat.of (Localization.Away b) :=
    CommRingCat.ofHom (algebraMap B (Localization.Away b))
  let comm : phi ≫ j =
      CommRingCat.ofHom ((algebraMap B (Localization.Away b)).comp phi.hom) := by
    rfl
  have ht := P.restriction_targetRestrict j comm inferInstance ha hA hB
    inferInstance h (P.awayTarget_quasiFinite hA hB h b) x
  refine (congrArg (eqToHom (P.awayTargetModule_eq hA hB h b)).hom ht).trans ?_
  clear ht
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := P.awayTargetFiniteAlgebra b
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      rw [awayTargetRestriction_tmul]
      exact awayTargetModule_eq_tmul P hA hB h b l
        (algebraMap B (Localization.Away b) y)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Target localization commutes with canonical comparison of arbitrary finite/open
presentations, using the specified equality transports on the localized modules. -/
theorem awayTargetRestriction_canonicalIso
    {A B : CommRingCat.{u}} {phi : A ⟶ B} (P Q : Presentation phi)
    (ha : IsOpenImmersion (Spec.map (𝟙 A)))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (b : B)
    (x : P.module hA hB h) :
    (eqToHom (Q.awayTargetModule_eq hA hB h b)).hom
      (((P.awayTarget b).canonicalIso (Q.awayTarget b) hA inferInstance
          (P.awayTarget_quasiFinite hA hB h b)).hom
        ((eqToHom (P.awayTargetModule_eq hA hB h b).symm).hom
          (P.awayTargetRestriction hA hB h b x))) =
      Q.awayTargetRestriction hA hB h b ((P.canonicalIso Q hA hB h).hom x) := by
  have cancel {M N : ModuleCat (Localization.Away b)} (e : M = N) (z : M) :
      (eqToHom e.symm).hom ((eqToHom e).hom z) = z := by
    subst N
    rfl
  rw [← restriction_awayTarget P ha hA hB h b x, cancel]
  rw [restriction_canonicalIso_target]
  rw [← restriction_canonicalIso_source P (𝟙 A)
    (CommRingCat.ofHom (algebraMap B (Localization.Away b))) (by ext a; rfl)
    Q (Q.awayTarget b) ha inferInstance hA hB hA inferInstance h
    (P.awayTarget_quasiFinite hA hB h b) x]
  exact restriction_awayTarget Q ha hA hB h b _


/-- The principal-open square for simultaneous localization. -/
theorem away_square {A B : CommRingCat.{u}} (phi : A ⟶ B) (a : A) :
    phi ≫ CommRingCat.ofHom (algebraMap B (Localization.Away (phi.hom a))) =
      CommRingCat.ofHom (algebraMap A (Localization.Away a)) ≫
        CommRingCat.ofHom (Localization.awayMap phi.hom a) := by
  ext x
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous principal restriction localizes the functional and the target coefficient. -/
theorem awayRestriction_tmul {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    letI := P.toFinite.hom.toAlgebra
    letI := hA
    letI := P.finite
    letI := P.toTarget.hom.toAlgebra
    letI : Algebra (Localization.Away a) (Localization.Away (P.toFinite.hom a)) :=
      Localization.Away.Relative.mapAlgebra P.toFinite.hom a
    letI : Algebra (Localization.Away (P.toFinite.hom a))
        (Localization.Away (phi.hom a)) := (P.awayToTarget a).toAlgebra
    ∀ (l : Module.Dual A P.finiteModel) (y : B),
      P.awayRestriction hA hB h a (l ⊗ₜ[P.finiteModel] y) =
        RelativeDualizingModule.awayDualEquiv A P.finiteModel a
          (LocalizedModule.mk l 1) ⊗ₜ[Localization.Away (P.toFinite.hom a)]
            algebraMap B (Localization.Away (phi.hom a)) y := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := P.isScalarTower
  letI := hA
  letI := hB
  letI := P.finite
  letI := Localization.Away.Relative.mapAlgebra phi.hom a
  letI := RelativeDualizingModule.awayMap_scalarTower A B a
  intro l y
  change (RelativeDualizingModule.awayBaseIso A P.finiteModel
    (Localization.Away (phi.hom a))
    (RelativeDualizingModule.quasiFiniteAwayTarget A B (P.quasiFinite h) (phi.hom a))
    (RelativeDualizingModule.openAwayTarget P.finiteModel B P.openImmersion (phi.hom a)) a).hom
      (P.awayTargetRestriction hA hB h (phi.hom a) (l ⊗ₜ[P.finiteModel] y)) = _
  erw [awayTargetRestriction_tmul]
  exact RelativeDualizingModule.awayBaseIso_hom_tmul A P.finiteModel
    (Localization.Away (phi.hom a))
    (RelativeDualizingModule.quasiFiniteAwayTarget A B (P.quasiFinite h) (phi.hom a))
    (RelativeDualizingModule.openAwayTarget P.finiteModel B P.openImmersion (phi.hom a))
    a l (algebraMap B (Localization.Away (phi.hom a)) y)

set_option backward.isDefEq.respectTransparency false in
/-- The original affine-square restriction agrees with the explicit simultaneous
localization comparison, for an arbitrary finite/open presentation. -/
theorem restriction_away {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    P.restriction (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
      (CommRingCat.ofHom (algebraMap B (Localization.Away (phi.hom a))))
      (away_square phi a) (P.away hA a) inferInstance inferInstance
      hA hB inferInstance inferInstance h (P.away_quasiFinite hA h a) x =
        P.awayRestriction hA hB h a x := by
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := P.isScalarTower
  letI := hA
  letI := hB
  letI := P.finite
  let u := CommRingCat.ofHom (algebraMap A (Localization.Away a))
  let v := CommRingCat.ofHom (algebraMap B (Localization.Away (phi.hom a)))
  let Q := P.away hA a
  let R := P.restrict u v (away_square phi a) inferInstance inferInstance
  let nativeAlg : Algebra A (Localization.Away a) := inferInstance
  let hloc : IsLocalization.Away a (Localization.Away a) := inferInstance
  letI := u.hom.toAlgebra
  letI : Module A (Localization.Away a) := u.hom.toAlgebra.toModule
  letI : SMul A (Localization.Away a) := u.hom.toAlgebra.toSMul
  letI : IsLocalization.Away a (Localization.Away a) := ⟨hloc.toIsLocalizationMap⟩
  letI : Algebra P.finiteModel (Localization.Away a ⊗[A] P.finiteModel) :=
    Algebra.TensorProduct.rightAlgebra
  let e : (Localization.Away a ⊗[A] P.finiteModel) ≃ₐ[P.finiteModel]
      Localization.Away (P.toFinite.hom a) :=
    IsLocalization.Away.tensorRightEquiv (R := A)
      (A := Localization.Away a) (r := a) P.finiteModel
  have ec (c : P.finiteModel) :
      e ((1 : Localization.Away a) ⊗ₜ[A] c) =
        algebraMap P.finiteModel (Localization.Away (P.toFinite.hom a)) c := by
    simpa only [Algebra.TensorProduct.right_algebraMap_apply,
      RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply] using e.commutes c
  have he : e.toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := A)
        (A := Localization.Away a) (B := P.finiteModel)) =
      Localization.awayMap P.toFinite.hom a := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext r
    change e (algebraMap A (Localization.Away a) r ⊗ₜ[A] (1 : P.finiteModel)) =
      Localization.awayMap P.toFinite.hom a (algebraMap A (Localization.Away a) r)
    have ht : algebraMap A (Localization.Away a) r ⊗ₜ[A] (1 : P.finiteModel) =
        (1 : Localization.Away a) ⊗ₜ[A] P.toFinite.hom r := by
      have H : (r • (1 : Localization.Away a)) ⊗ₜ[A] (1 : P.finiteModel) =
          (1 : Localization.Away a) ⊗ₜ[A] (r • (1 : P.finiteModel)) :=
        Quotient.sound' <| AddConGen.Rel.of _ _ <|
          TensorProduct.Eqv.of_smul r (1 : Localization.Away a) (1 : P.finiteModel)
      simpa only [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] using H
    rw [ht]
    change e ((1 : Localization.Away a) ⊗ₜ[A] P.toFinite.hom r) = _
    rw [ec]
    letI : Algebra A (Localization.Away a) := nativeAlg
    letI : IsLocalization.Away a (Localization.Away a) := hloc
    change algebraMap P.finiteModel (Localization.Away (P.toFinite.hom a))
        (P.toFinite.hom r) =
      Localization.awayMap P.toFinite.hom a (algebraMap A (Localization.Away a) r)
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  letI := Q.toFinite.hom.toAlgebra
  letI := Q.toTarget.hom.toAlgebra
  letI : Algebra (Localization.Away a) (Localization.Away (P.toFinite.hom a)) :=
    Localization.Away.Relative.mapAlgebra P.toFinite.hom a
  letI : Algebra (Localization.Away (P.toFinite.hom a))
      (Localization.Away (phi.hom a)) := (P.awayToTarget a).toAlgebra
  letI := R.toFinite.hom.toAlgebra
  letI := R.toTarget.hom.toAlgebra
  letI : Algebra (Localization.Away a) (Localization.Away a ⊗[A] P.finiteModel) :=
    R.toFinite.hom.toAlgebra
  letI : Module (Localization.Away a) (Localization.Away a ⊗[A] P.finiteModel) :=
    R.toFinite.hom.toAlgebra.toModule
  letI : Module R.finiteModel
      (Algebra.DualModule.of (Localization.Away a) R.finiteModel) :=
    Algebra.DualModule.module (Localization.Away a) R.finiteModel
  let i : R.finiteModel →ₐ[Localization.Away a] Q.finiteModel :=
    { e.toRingHom with
      commutes' := fun r ↦ congrArg (fun f : Localization.Away a →+*
        Localization.Away (P.toFinite.hom a) ↦ f r) he }
  have hi : Q.toTarget.hom.comp (refinementRingHom R Q i) = R.toTarget.hom := by
    apply Algebra.TensorProduct.ringHom_ext <;> ext c
    · change P.awayToTarget a (e (c ⊗ₜ[A] (1 : P.finiteModel))) =
        restrictionTarget P u v (away_square phi a) (c ⊗ₜ[A] (1 : P.finiteModel))
      rw [show e (c ⊗ₜ[A] (1 : P.finiteModel)) =
        Localization.awayMap P.toFinite.hom a c from
          congrArg (fun f : Localization.Away a →+* _ ↦ f c) he]
      simpa [restrictionTarget] using congrArg (fun f : CommRingCat.of (Localization.Away a) ⟶
        CommRingCat.of (Localization.Away (phi.hom a)) ↦ f.hom c) (P.away_fac a)
    · change P.awayToTarget a (e ((1 : Localization.Away a) ⊗ₜ[A] c)) =
        restrictionTarget P u v (away_square phi a) ((1 : Localization.Away a) ⊗ₜ[A] c)
      rw [ec]
      simp [awayToTarget, RelativeDualizingModule.awayFactorMap, restrictionTarget,
        IsLocalization.Away.lift_eq] <;> rfl
  have hsurj : Function.Surjective i := e.surjective
  have cancel (z : R.module inferInstance inferInstance (P.away_quasiFinite hA h a)) :
      (Q.canonicalIso R inferInstance inferInstance (P.away_quasiFinite hA h a)).hom
        ((R.canonicalIso Q inferInstance inferInstance (P.away_quasiFinite hA h a)).hom z) = z := by
    have ht := congrArg (fun E : R.module inferInstance inferInstance (P.away_quasiFinite hA h a) ≅
        R.module inferInstance inferInstance (P.away_quasiFinite hA h a) ↦ E.hom z)
      (canonicalIso_trans R Q R inferInstance inferInstance (P.away_quasiFinite hA h a))
    simpa only [Iso.trans_hom, ModuleCat.comp_apply, canonicalIso_refl,
      Iso.refl_hom, ModuleCat.id_apply] using ht
  apply (Q.canonicalIso R inferInstance inferInstance
    (P.away_quasiFinite hA h a)).toLinearEquiv.injective
  change (Q.canonicalIso R inferInstance inferInstance (P.away_quasiFinite hA h a)).hom
    ((R.canonicalIso Q inferInstance inferInstance (P.away_quasiFinite hA h a)).hom
      (P.restrictFunction u v (away_square phi a) inferInstance inferInstance
        hA hB inferInstance inferInstance h (P.away_quasiFinite hA h a) x)) =
    (Q.canonicalIso R inferInstance inferInstance (P.away_quasiFinite hA h a)).hom
      (P.awayRestriction hA hB h a x)
  rw [cancel, canonicalIso_of_refinement R Q _ _ _ i hi]
  dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
    Algebra.DualModule.of, ModuleCat.of] at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l y =>
      rw [awayRestriction_tmul]
      erw [comparison_tmul_of_surjective R Q _ _ _ i hi hsurj]
      change (show Algebra.DualModule.of (Localization.Away a) R.finiteModel from
          baseChangeFunctional A (Localization.Away a) P.finiteModel l) ⊗ₜ[R.finiteModel]
          algebraMap B (Localization.Away (phi.hom a)) y =
        (show Algebra.DualModule.of (Localization.Away a) R.finiteModel from
          (RelativeDualizingModule.awayDualEquiv A P.finiteModel a
            (LocalizedModule.mk l 1)).comp i.toLinearMap) ⊗ₜ[R.finiteModel]
          algebraMap B (Localization.Away (phi.hom a)) y
      congr 1
      apply DFunLike.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r c =>
          change (Module.Dual.baseChange (Localization.Away a) l) (r ⊗ₜ[A] c) =
            RelativeDualizingModule.awayDualEquiv A P.finiteModel a
              (LocalizedModule.mk l 1) (i (r ⊗ₜ[A] c))
          rw [show i (r ⊗ₜ[A] c) = r • algebraMap P.finiteModel
              (Localization.Away (P.toFinite.hom a)) c from by
            change e (r ⊗ₜ[A] c) = Localization.awayMap P.toFinite.hom a r *
              algebraMap P.finiteModel (Localization.Away (P.toFinite.hom a)) c
            calc
              e (r ⊗ₜ[A] c) =
                  e ((r ⊗ₜ[A] (1 : P.finiteModel)) *
                    ((1 : Localization.Away a) ⊗ₜ[A] c)) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              _ = e (r ⊗ₜ[A] (1 : P.finiteModel)) *
                  e ((1 : Localization.Away a) ⊗ₜ[A] c) := map_mul e _ _
              _ = _ := congrArg₂ (· * ·)
                (congrArg (fun f : Localization.Away a →+* _ ↦ f r) he)
                (ec c)]
          have hc : RelativeDualizingModule.awayDualEquiv A P.finiteModel a
                (LocalizedModule.mk l 1)
                (algebraMap P.finiteModel (Localization.Away (P.toFinite.hom a)) c) =
              algebraMap A (Localization.Away a) (l c) :=
            RelativeDualizingModule.awayDualEquiv_apply A P.finiteModel a l c
          rw [map_smul, hc]
          simp only [Module.Dual.baseChange_apply_tmul, Algebra.smul_def,
            Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
      | add z w hz hw => simp only [map_add, hz, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Linear view of the *original* restriction which localizes the base and fixes
`B[phi(a)⁻¹]`. The only transport is the specified equality of source modules. -/
noncomputable def awayBaseRestriction {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    P.awayTargetModule hA hB h (phi.hom a) ⟶
      (P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a) :=
  ModuleCat.ofHom
    (({ toFun := (P.awayTarget (phi.hom a)).restriction
          (CommRingCat.ofHom (algebraMap A (Localization.Away a))) (𝟙 _)
          (by simpa using away_square phi a) (P.away hA a)
          inferInstance (by rw [Spec.map_id]; infer_instance)
          hA inferInstance inferInstance inferInstance
          (P.awayTarget_quasiFinite hA hB h (phi.hom a))
          (P.away_quasiFinite hA h a)
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          exact map_smulₛₗ _ r x } :
      (P.awayTarget (phi.hom a)).module hA inferInstance
        (P.awayTarget_quasiFinite hA hB h (phi.hom a)) →ₗ[Localization.Away (phi.hom a)]
        (P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a)).comp
      (eqToHom (P.awayTargetModule_eq hA hB h (phi.hom a)).symm).hom)

set_option backward.isDefEq.respectTransparency false in
/-- The fixed base restriction, on numerators, is simultaneous restriction. -/
theorem awayBaseRestriction_numerator {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.module hA hB h) :
    P.awayBaseRestriction hA hB h a (P.awayTargetRestriction hA hB h (phi.hom a) x) =
      P.awayRestriction hA hB h a x := by
  have hid : IsOpenImmersion (Spec.map (𝟙 A)) := by
    rw [Spec.map_id]; infer_instance
  have cancel {M N : ModuleCat (Localization.Away (phi.hom a))}
      (e : M = N) (z : M) :
      (eqToHom e.symm).hom ((eqToHom e).hom z) = z := by subst N; rfl
  change (P.awayTarget (phi.hom a)).restriction
    (CommRingCat.ofHom (algebraMap A (Localization.Away a))) (𝟙 _)
    (by simpa using away_square phi a) (P.away hA a)
    inferInstance (by rw [Spec.map_id]; infer_instance)
    hA inferInstance inferInstance inferInstance
    (P.awayTarget_quasiFinite hA hB h (phi.hom a))
    (P.away_quasiFinite hA h a)
    ((eqToHom (P.awayTargetModule_eq hA hB h (phi.hom a)).symm).hom
      (P.awayTargetRestriction hA hB h (phi.hom a) x)) = _
  rw [← restriction_awayTarget P hid hA hB h (phi.hom a) x]
  rw [cancel]
  rw [restriction_comp
    (comm₀₂ := by simpa using away_square phi a)
    (ha₀₂ := by simpa using
      (inferInstance : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))))
    (hb₀₂ := by simpa using
      (inferInstance : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom
          (algebraMap B (Localization.Away (phi.hom a)))))))]
  calc
    _ = P.restriction (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
        (CommRingCat.ofHom (algebraMap B (Localization.Away (phi.hom a))))
        (away_square phi a) (P.away hA a) inferInstance inferInstance
        hA hB inferInstance inferInstance h (P.away_quasiFinite hA h a) x := by
      apply restriction_congr <;> simp
    _ = _ := restriction_away P hA hB h a x

/-- The original fixed-target restriction is exactly the explicit base comparison. -/
theorem awayBaseRestriction_eq {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    P.awayBaseRestriction hA hB h a = (P.awayBaseChangeIso hA hB h a).hom := by
  letI := Module.compHom (P.awayTargetModule hA hB h (phi.hom a))
    (algebraMap B (Localization.Away (phi.hom a)))
  letI := Module.compHom
    ((P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a))
    (algebraMap B (Localization.Away (phi.hom a)))
  letI : IsScalarTower B (Localization.Away (phi.hom a))
      (P.awayTargetModule hA hB h (phi.hom a)) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower B (Localization.Away (phi.hom a))
      ((P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a)) :=
    IsScalarTower.of_compHom _ _ _
  let f : P.module hA hB h →ₗ[B] P.awayTargetModule hA hB h (phi.hom a) :=
    { toFun := P.awayTargetRestriction hA hB h (phi.hom a)
      map_add' := map_add _
      map_smul' := fun r x ↦
        (P.awayTargetRestriction hA hB h (phi.hom a)).map_smulₛₗ r x }
  letI : IsLocalizedModule (Submonoid.powers (phi.hom a)) f :=
    P.awayTargetRestriction_isLocalizedModule hA hB h (phi.hom a)
  letI := isLocalizedModule_id (Submonoid.powers (phi.hom a))
    ((P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a))
    (Localization.Away (phi.hom a))
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective B
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers (phi.hom a)) f
    (LinearMap.id : _ →ₗ[B] _)
  ext x
  exact (awayBaseRestriction_numerator P hA hB h a x).trans
    (awayBaseChangeIso_restriction P hA hB h a x).symm

/-- In particular the specified fixed-target restriction is bijective. -/
theorem awayBaseRestriction_bijective {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A) :
    Function.Bijective (P.awayBaseRestriction hA hB h a) := by
  rw [awayBaseRestriction_eq]
  exact (P.awayBaseChangeIso hA hB h a).toLinearEquiv.bijective

/-- The explicit base comparison inverse is a left inverse of the original restriction. -/
theorem awayBaseRestriction_inv_apply {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : P.awayTargetModule hA hB h (phi.hom a)) :
    (P.awayBaseChangeIso hA hB h a).inv (P.awayBaseRestriction hA hB h a x) = x := by
  rw [awayBaseRestriction_eq]
  exact (P.awayBaseChangeIso hA hB h a).toLinearEquiv.symm_apply_apply x

/-- The same explicit inverse is a right inverse of the original restriction. -/
theorem awayBaseRestriction_apply_inv {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom) (a : A)
    (x : (P.away hA a).module inferInstance inferInstance (P.away_quasiFinite hA h a)) :
    P.awayBaseRestriction hA hB h a ((P.awayBaseChangeIso hA hB h a).inv x) = x := by
  rw [awayBaseRestriction_eq]
  exact (P.awayBaseChangeIso hA hB h a).toLinearEquiv.apply_symm_apply x

end Presentation

end Algebra.RelativeDualizingModule
