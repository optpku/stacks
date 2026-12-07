module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallCarrierUniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallEtale

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.Small.ModuleUniverseComparison

/-! The coefficient-independent constant-module lift is owned by the small
étale leaf; this facade keeps it available beside the structure-sheaf lift. -/
abbrev constantModuleLift (Λ : Type u) [Ring Λ] :
    ModuleCat.{u} Λ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} Λ) :=
  SmallEtale.constantModuleUniverseLift Λ

abbrev carrierUniverseLift (Λ : Type v) [Ring Λ] :
    ModuleCat.{w} Λ ⥤ ModuleCat.{max w u} Λ :=
  SmallEtale.moduleCarrierUniverseLift Λ

/-- Enlarge only section carriers on the original small étale ringed site. -/
abbrev carrierLift (T : Scheme.{u}) :
    RingedSite.ModuleCat.{u} (ringedSite T) ⥤
      RingedSite.ModuleCat.{u + 1} (ringedSite T) :=
  SheafOfModules.CarrierUniverseLift.functor (structureSheaf T)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Restrict the lifted coefficients along the actual ring homomorphism
`r ↦ ULift.up r`.  This changes the scalar action, not the carriers. -/
def lowerCoefficients (T : Scheme.{u}) :
    RingedSite.ModuleCat.{u + 1} (liftedRingedSite T) ⥤
      RingedSite.ModuleCat.{u + 1} (ringedSite T) where
  obj M := {
    val := {
      obj V := (ModuleCat.restrictScalars
        (ULift.ringEquiv.symm : (structureSheaf T).obj.obj V ≃+*
          ULift.{u + 1} ((structureSheaf T).obj.obj V)).toRingHom).obj (M.val.obj V)
      map {V W} g := ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars
          (ULift.ringEquiv.symm : (structureSheaf T).obj.obj V ≃+*
            ULift.{u + 1} ((structureSheaf T).obj.obj V)).toRingHom).obj (M.val.obj V))
        (Y := (ModuleCat.restrictScalars ((structureSheaf T).obj.map g).hom).obj
          ((ModuleCat.restrictScalars
            (ULift.ringEquiv.symm : (structureSheaf T).obj.obj W ≃+*
              ULift.{u + 1} ((structureSheaf T).obj.obj W)).toRingHom).obj (M.val.obj W))) {
        toFun := M.val.map g
        map_add' := (M.val.map g).hom.map_add
        map_smul' := fun r x ↦ M.val.map_smul g (ULift.up r) x }
      map_id := by intro V; ext x; exact ConcreteCategory.congr_hom (M.val.presheaf.map_id V) x
      map_comp := by intro V W Z f g; ext x; exact M.val.map_comp_apply f g x }
    isSheaf := M.isSheaf }
  map {M N} f := { val := {
    app V := ModuleCat.ofHom
      (X := (ModuleCat.restrictScalars
        (ULift.ringEquiv.symm : (structureSheaf T).obj.obj V ≃+*
          ULift.{u + 1} ((structureSheaf T).obj.obj V)).toRingHom).obj (M.val.obj V))
      (Y := (ModuleCat.restrictScalars
        (ULift.ringEquiv.symm : (structureSheaf T).obj.obj V ≃+*
          ULift.{u + 1} ((structureSheaf T).obj.obj V)).toRingHom).obj (N.val.obj V)) {
      toFun := f.val.app V
      map_add' := (f.val.app V).hom.map_add
      map_smul' := fun r x ↦ (f.val.app V).hom.map_smul (ULift.up r) x }
    naturality := fun g ↦ by ext x; exact PresheafOfModules.naturality_apply f.val g x } }
  map_id := by intro M; ext V x; rfl
  map_comp := by intro M N P f g; ext V x; rfl

/-- Modules on the small étale site lift by universe lifting their sections and
transporting coefficients to the lifted structure sheaf. -/
def lift (T : Scheme.{u}) :
    RingedSite.ModuleCat.{u} (ringedSite T) ⥤
      RingedSite.ModuleCat.{u + 1} (liftedRingedSite T) :=
  let coefficientIso : SheafOfModules.UniverseLift.ring (structureSheaf T) ≅
      (liftedRingedSite T).structureSheaf :=
    (fullyFaithfulSheafToPresheaf T.smallEtaleTopology RingCat.{u + 1}).preimageIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; ext x; rfl))
  SheafOfModules.UniverseLift.functor (structureSheaf T) ⋙
    (SheafOfModules.CoefficientPresentation.equivalence coefficientIso).functor

/-- Sections of a lifted small étale module are literally universe lifts of
its original sections. -/
theorem lift_carrier (T : Scheme.{u}) (M : RingedSite.ModuleCat.{u} (ringedSite T))
    (V : T.Etaleᵒᵖ) :
    (((lift T).obj M).val.obj V : Type (u + 1)) = ULift.{u + 1} (M.val.obj V) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The two lifts live over different coefficient sheaves.  After restricting
scalars along `up`, their comparison is identity on the lifted sections. -/
def carrierCoefficientIso (T : Scheme.{u}) :
    carrierLift T ≅ lift T ⋙ lowerCoefficients T :=
  NatIso.ofComponents (fun M ↦ {
    hom := { val := {
      app V := ModuleCat.ofHom
        (X := ((carrierLift T).obj M).val.obj V)
        (Y := ((lowerCoefficients T).obj ((lift T).obj M)).val.obj V) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    inv := { val := {
      app V := ModuleCat.ofHom
        (X := ((lowerCoefficients T).obj ((lift T).obj M)).val.obj V)
        (Y := ((carrierLift T).obj M).val.obj V) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    hom_inv_id := by ext V x; rfl
    inv_hom_id := by ext V x; rfl }) (by intros; ext V x; rfl)

@[simp] theorem carrierCoefficientIso_hom_up (T : Scheme.{u})
    (M : RingedSite.ModuleCat.{u} (ringedSite T)) (V : T.Etaleᵒᵖ)
    (x : M.val.obj V) :
    ((carrierCoefficientIso T).hom.app M).val.app V (ULift.up x) = ULift.up x := rfl

/-- Entry into the precise fixed-coefficient carrier model used by 071N. -/
def associatedCarrierIso (T : Scheme.{u}) (F : T.Modules) [F.IsQuasicoherent] :
    (carrierLift T).obj (AssociatedModule.small .etale T F) ≅
      AssociatedModule.smallCarrierUniverseLift .etale T F :=
  AssociatedModule.smallCarrierUniverseLiftIso .etale T F

/-- The carrier lift of the native small étale unit is the carrier-lifted
associated module of the native scheme structure module. -/
def carrierUnitIso (T : Scheme.{u}) :
    (carrierLift T).obj (SheafOfModules.unit (structureSheaf T)) ≅
      AssociatedModule.smallCarrierUniverseLift .etale T
        (SheafOfModules.unit T.ringCatSheaf) :=
  (carrierLift T).mapIso (AssociatedModule.smallUnitIso .etale T).symm ≪≫
    associatedCarrierIso T (SheafOfModules.unit T.ringCatSheaf)

@[simp] theorem carrierUnitIso_hom_up (T : Scheme.{u}) (A : T.Etaleᵒᵖ)
    (x : (SheafOfModules.unit (structureSheaf T)).val.obj A) :
    (carrierUnitIso T).hom.val.app A (ULift.up x) =
      ULift.up ((AssociatedModule.smallUnitChartIso .etale T A).inv x) := rfl

@[simp] theorem carrierUnitIso_inv_up (T : Scheme.{u}) (A : T.Etaleᵒᵖ)
    (x : (AssociatedModule.small .etale T
      (SheafOfModules.unit T.ringCatSheaf)).val.obj A) :
    (carrierUnitIso T).inv.val.app A (ULift.up x) =
      ULift.up ((AssociatedModule.smallUnitChartIso .etale T A).hom x) := rfl

/-- The lifted unit comparison commutes with the actual chart restrictions. -/
theorem carrierUnitIso_hom_restrict (T : Scheme.{u}) {A B : T.Etaleᵒᵖ}
    (a : A ⟶ B) (x : ((carrierLift T).obj
      (SheafOfModules.unit (structureSheaf T))).val.obj A) :
    (carrierUnitIso T).hom.val.app B
        (((carrierLift T).obj (SheafOfModules.unit (structureSheaf T))).val.map a x) =
      (AssociatedModule.smallCarrierUniverseLift .etale T
        (SheafOfModules.unit T.ringCatSheaf)).val.map a
          ((carrierUnitIso T).hom.val.app A x) :=
  PresheafOfModules.naturality_apply (carrierUnitIso T).hom.val a x

end AlgebraicGeometry.Scheme.Etale.Small.ModuleUniverseComparison
