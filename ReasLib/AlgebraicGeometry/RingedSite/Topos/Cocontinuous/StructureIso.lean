module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Structure-ring isomorphism for cocontinuous inverse image

An isomorphism of the restricted ring presheaf with the source structure
presheaf supplies an actual backward map through the sheafification unit.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Cocontinuous

section UnderlyingLinearComparison

variable {C : Type uX} [Category.{vX} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) [J.HasSheafCompose (forget RingCat.{w})]
variable {M N : SheafOfModules.{w} R}
variable (a : (Sheaf.InternalModule.ToInternal.underlying R).obj M ≅
  (Sheaf.InternalModule.ToInternal.underlying R).obj N)
variable (hadd : ∀ (U : Cᵒᵖ) (x y : M.val.obj U),
  a.hom.hom.app U (x + y) =
    (inferInstance : Add (N.val.obj U)).add (a.hom.hom.app U x) (a.hom.hom.app U y))
variable (hsmul : ∀ (U : Cᵒᵖ) (r : R.obj.obj U) (x : M.val.obj U),
  a.hom.hom.app U (r • x) =
    (inferInstance : SMul (R.obj.obj U) (N.val.obj U)).smul r (a.hom.hom.app U x))

/-- Bundle the two specified section functions as a linear equivalence.
The hypotheses concern these functions; no inverse is selected. -/
def moduleSectionEquivOfUnderlying (U : Cᵒᵖ) : M.val.obj U ≃ₗ[R.obj.obj U] N.val.obj U where
  toFun := a.hom.hom.app U
  invFun := a.inv.hom.app U
  left_inv x := congrArg (fun f ↦ f.hom.app U x) a.hom_inv_id
  right_inv x := congrArg (fun f ↦ f.hom.app U x) a.inv_hom_id
  map_add' := hadd U
  map_smul' := hsmul U

/-- Lift a specified underlying sheaf isomorphism whose forward function is
linear to an isomorphism of module sheaves, with the same two functions. -/
def moduleIsoOfUnderlying : M ≅ N :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk
      (M₁ := M.val) (M₂ := N.val)
      (fun U ↦ (moduleSectionEquivOfUnderlying R a hadd hsmul U).toModuleIso)
      (fun {U V} f ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact CategoryTheory.congr_fun (a.hom.hom.naturality f) x))

variable {A : Type uY} [Category.{vY} A]
variable (F H : A ⥤ SheafOfModules.{w} R)
variable (b : F ⋙ Sheaf.InternalModule.ToInternal.underlying R ≅
  H ⋙ Sheaf.InternalModule.ToInternal.underlying R)

/-- Lift the specified natural comparison to module sheaves when its section
functions preserve addition and the original scalar action. -/
def moduleNatIsoOfUnderlying
    (hadd : ∀ (M : A) (U : Cᵒᵖ) (x y : (F.obj M).val.obj U),
      (b.hom.app M).hom.app U (x + y) =
        (inferInstance : Add ((H.obj M).val.obj U)).add
          ((b.hom.app M).hom.app U x) ((b.hom.app M).hom.app U y))
    (hsmul : ∀ (M : A) (U : Cᵒᵖ) (r : R.obj.obj U) (x : (F.obj M).val.obj U),
      (b.hom.app M).hom.app U (r • x) =
        (inferInstance : SMul (R.obj.obj U) ((H.obj M).val.obj U)).smul r
          ((b.hom.app M).hom.app U x)) : F ≅ H :=
  NatIso.ofComponents
    (fun M ↦ moduleIsoOfUnderlying R (b.app M) (hadd M) (hsmul M))
    (fun {M N} f ↦ by
      ext U x
      exact congrArg (fun g ↦ g.hom.app U x) (b.hom.naturality f))

end UnderlyingLinearComparison

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable (G : X.carrier ⥤ Y.carrier) [G.IsCocontinuous X.siteTopology Y.siteTopology]
variable [HasSheafify X.siteTopology (Type w)]
variable [∀ P : X.carrierᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension P]
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (e : G.op ⋙ Y.structureSheaf.obj ≅ X.structureSheaf.obj)

/-- The actual backward underlying sheaf map: use the supplied presheaf inverse,
then the sheafification unit and the canonical ring-forgetful comparison. -/
def structureMapInverseUnderlying :
    Hom.underlyingStructureSheaf X ⟶
      (sheafCompose X.siteTopology (forget RingCat.{w})).obj
        ((toTopos G).ringInverseImage.obj Y.structureSheaf) :=
  (show Hom.underlyingStructureSheaf X ⟶
      (toTopos G).inverseImage.obj (Hom.underlyingStructureSheaf Y) from
    ⟨Functor.whiskerRight e.inv (forget RingCat.{w}) ≫
      toSheafify X.siteTopology (G.op ⋙ Y.structureSheaf.obj ⋙ forget RingCat.{w})⟩) ≫
    (toTopos G).ringInverseImageForgetIso.inv.app Y.structureSheaf

/-- The inverse structure-map function preserves the multiplicative identity. -/
private theorem structureMapInv_map_one (U : X.carrierᵒᵖ) :
    let source : RingCat.{w} := X.structureSheaf.obj.obj U
    let target : RingCat.{w} := ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U
    let backward : source → target := (structureMapInverseUnderlying G e).hom.app U
    backward (1 : source) = (1 : target) := sorry

/-- The inverse structure-map function preserves multiplication. -/
private theorem structureMapInv_map_mul (U : X.carrierᵒᵖ) :
    let source : RingCat.{w} := X.structureSheaf.obj.obj U
    let target : RingCat.{w} := ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U
    let backward : source → target := (structureMapInverseUnderlying G e).hom.app U
    ∀ x y : source, backward (x * y) = (backward x : target) * backward y := sorry

/-- The inverse structure-map function preserves zero. -/
private theorem structureMapInv_map_zero (U : X.carrierᵒᵖ) :
    let source : RingCat.{w} := X.structureSheaf.obj.obj U
    let target : RingCat.{w} := ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U
    let backward : source → target := (structureMapInverseUnderlying G e).hom.app U
    backward (0 : source) = (0 : target) := sorry

/-- The inverse structure-map function preserves addition. -/
private theorem structureMapInv_map_add (U : X.carrierᵒᵖ) :
    let source : RingCat.{w} := X.structureSheaf.obj.obj U
    let target : RingCat.{w} := ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U
    let backward : source → target := (structureMapInverseUnderlying G e).hom.app U
    ∀ x y : source, backward (x + y) = (backward x : target) + backward y := sorry

/-- The sectionwise ring homomorphism induced by the inverse structure-map function. -/
private def structureMapInvApp (U : X.carrierᵒᵖ) :
    X.structureSheaf.obj.obj U ⟶
      ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U :=
  let source : RingCat.{w} := X.structureSheaf.obj.obj U
  let target : RingCat.{w} := ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.obj U
  @RingCat.ofHom source target source.ring target.ring
    { toFun := (structureMapInverseUnderlying G e).hom.app U
      map_one' := structureMapInv_map_one G e U
      map_mul' := structureMapInv_map_mul G e U
      map_zero' := structureMapInv_map_zero G e U
      map_add' := structureMapInv_map_add G e U }

/-- The sectionwise inverse structure maps commute with restriction. -/
private theorem structureMapInv_naturality {U V : X.carrierᵒᵖ} (f : U ⟶ V) :
    X.structureSheaf.obj.map f ≫ structureMapInvApp G e V =
      structureMapInvApp G e U ≫
        ((toTopos G).ringInverseImage.obj Y.structureSheaf).obj.map f := sorry

/-- The inverse structure-map function, bundled as a morphism of ring sheaves. -/
def structureMapInv :
    X.structureSheaf ⟶ (toTopos G).ringInverseImage.obj Y.structureSheaf where
  hom :=
    { app := structureMapInvApp G e
      naturality := fun _ _ f ↦ structureMapInv_naturality G e f }

/-- The structure map followed by its specified inverse is the identity. -/
private theorem structureMapIso_hom_inv_id :
    structureMap G e.hom ≫ structureMapInv G e = 𝟙 _ := sorry

/-- The specified inverse followed by the structure map is the identity. -/
private theorem structureMapIso_inv_hom_id :
    structureMapInv G e ≫ structureMap G e.hom = 𝟙 _ := sorry

/-- The cocontinuous structure map is an isomorphism with its specified inverse. -/
def structureMapIso :
    (toTopos G).ringInverseImage.obj Y.structureSheaf ≅ X.structureSheaf where
  hom := structureMap G e.hom
  inv := structureMapInv G e
  hom_inv_id := structureMapIso_hom_inv_id G e
  inv_hom_id := structureMapIso_inv_hom_id G e

/-- The forward map of the structure-ring isomorphism is the structure map. -/
@[simp]
theorem structureMapIso_hom : (structureMapIso G e).hom = structureMap G e.hom := rfl

/-- The backward map of the structure-ring isomorphism is its specified inverse. -/
@[simp]
theorem structureMapIso_inv : (structureMapIso G e).inv = structureMapInv G e := rfl

/-- The reverse ring-map function is exactly the sheafification-unit function
of the given presheaf inverse. -/
@[simp]
theorem structureMapInv_app (U : X.carrierᵒᵖ) (r : X.structureSheaf.obj.obj U) :
    ((structureMapInv G e).hom.app U).hom r =
      (structureMapInverseUnderlying G e).hom.app U r := rfl

section ModuleRestriction

variable [G.IsContinuous X.siteTopology Y.siteTopology]
variable [HasSheafify Y.siteTopology (Type w)]

/-- Actual restriction of modules, with scalars transported by the given
inverse presheaf comparison. No inverse image module is selected. -/
def moduleRestriction : SheafOfModules.{w} Y.structureSheaf ⥤
    SheafOfModules.{w} X.structureSheaf :=
  SheafOfModules.pushforward (F := G) (ObjectProperty.homMk e.inv)

/-- Geometric inverse image transported through the specified structure map. -/
def moduleInverseImageRestriction : SheafOfModules.{w} Y.structureSheaf ⥤
    SheafOfModules.{w} X.structureSheaf :=
  (toTopos G).moduleInverseImage Y.structureSheaf ⋙
    SheafOfModules.restrictScalars (structureMapIso G e).inv

/-- The underlying comparison uses the canonical internal-module comparison
followed by the cocontinuous-to-restriction comparison. -/
def moduleRestrictionUnderlyingIso :
    moduleInverseImageRestriction G e ⋙
        Sheaf.InternalModule.ToInternal.underlying X.structureSheaf ≅
      moduleRestriction G e ⋙
        Sheaf.InternalModule.ToInternal.underlying X.structureSheaf :=
  (toTopos G).moduleInverseImageForgetIso Y.structureSheaf ≪≫
    Functor.isoWhiskerLeft
      (Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf)
      (Functor.CocontinuousPullback.comparisonIso.{w} G X.siteTopology Y.siteTopology)

/-- The specified comparison function preserves addition of local sections. -/
theorem moduleRestrictionComparison_map_add
    (M : SheafOfModules.{w} Y.structureSheaf) (U : X.carrierᵒᵖ)
    (x y : ((moduleInverseImageRestriction G e).obj M).val.obj U) :
    ((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U (x + y) =
      (inferInstance : Add (((moduleRestriction G e).obj M).val.obj U)).add
        (((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U x)
        (((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U y) := by
  sorry

/-- The specified comparison is linear over the original source structure
sheaf; this includes the inverse structure map used in scalar transport. -/
theorem moduleRestrictionComparison_map_smul
    (M : SheafOfModules.{w} Y.structureSheaf) (U : X.carrierᵒᵖ)
    (r : X.structureSheaf.obj.obj U)
    (x : ((moduleInverseImageRestriction G e).obj M).val.obj U) :
    ((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U (r • x) =
      (inferInstance : SMul (X.structureSheaf.obj.obj U)
        (((moduleRestriction G e).obj M).val.obj U)).smul r
        (((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U x) := by
  sorry

/-- A linear equivalence with both functions supplied by the existing
underlying sheaf isomorphism, rather than by choosing an inverse. -/
def moduleRestrictionSectionEquiv (M : SheafOfModules.{w} Y.structureSheaf)
    (U : X.carrierᵒᵖ) :
    ((moduleInverseImageRestriction G e).obj M).val.obj U ≃ₗ[X.structureSheaf.obj.obj U]
      ((moduleRestriction G e).obj M).val.obj U :=
  moduleSectionEquivOfUnderlying X.structureSheaf
    ((moduleRestrictionUnderlyingIso G e).app M)
    (moduleRestrictionComparison_map_add G e M)
    (moduleRestrictionComparison_map_smul G e M) U

/-- The linear comparison on each module sheaf, using the generic bundling
construction so the geometric inverse-image implementation stays abstract. -/
def moduleRestrictionComponentIso (M : SheafOfModules.{w} Y.structureSheaf) :
    (moduleInverseImageRestriction G e).obj M ≅ (moduleRestriction G e).obj M :=
  moduleIsoOfUnderlying X.structureSheaf
    ((moduleRestrictionUnderlyingIso G e).app M)
    (moduleRestrictionComparison_map_add G e M)
    (moduleRestrictionComparison_map_smul G e M)

/-- Geometric module inverse image and scalar transport agree with actual
module restriction, as a linear natural isomorphism. -/
def moduleRestrictionIso :
    moduleInverseImageRestriction G e ≅ moduleRestriction G e :=
  moduleNatIsoOfUnderlying X.structureSheaf
    (moduleInverseImageRestriction G e) (moduleRestriction G e)
    (moduleRestrictionUnderlyingIso G e)
    (moduleRestrictionComparison_map_add G e)
    (moduleRestrictionComparison_map_smul G e)

/-- Forgetting the linear comparison recovers the specified underlying
comparison, so subsequent coefficient comparisons retain the same maps. -/
@[simp]
theorem moduleRestrictionIso_hom_app (M : SheafOfModules.{w} Y.structureSheaf)
    (U : X.carrierᵒᵖ)
    (x : ((moduleInverseImageRestriction G e).obj M).val.obj U) :
    ((moduleRestrictionIso G e).hom.app M).val.app U x =
      ((moduleRestrictionUnderlyingIso G e).hom.app M).hom.app U x := rfl

@[simp]
theorem moduleRestrictionIso_inv_app (M : SheafOfModules.{w} Y.structureSheaf)
    (U : X.carrierᵒᵖ)
    (x : ((moduleRestriction G e).obj M).val.obj U) :
    ((moduleRestrictionIso G e).inv.app M).val.app U x =
      ((moduleRestrictionUnderlyingIso G e).inv.app M).hom.app U x := rfl

end ModuleRestriction

end RingedSite.Cocontinuous
