module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient

/-! # Structure modules and presentations of scheme restriction -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry (Scheme)

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}}

/-- The ringed-site composite from the small étale site of `ofOver U` to the open-subscheme
ringed site of `U.left`. -/
noncomputable def restrictToOpensHom (U : Over S) :
    RingedSite.Hom (ringedSite (ofOver U))
      (RingedSite.ofRingSheaf (Opens.grothendieckTopology (U.left : TopCat))
        ⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
          opensStructurePresheaf_isSheaf U.left⟩) :=
  RingedSite.Hom.comp (schemeEtaleRingedHom U) (smallEtaleToOpensRingedHom U.left)

/-- Continuity of the named restriction functor, projected from its ringed-site morphism. -/
theorem restrictToOpensHom_isContinuous (U : Over S) :
    (restrictToOpensHom U).base.IsContinuous
      (Opens.grothendieckTopology (U.left : TopCat)) (smallEtaleTopology (ofOver U)) :=
  RingedSite.Hom.base_isContinuous (restrictToOpensHom U)

/-- Identification of the two-stage module pushforward in `restrictToScheme` with pushforward
along `restrictToOpensHom`. -/
noncomputable def restrictToOpensPushforwardIso (U : Over S) :
    (schemeEtaleRingedHom U).modulePushforward.{u} ⋙
        (smallEtaleToOpensRingedHom U.left).modulePushforward.{u} ≅
      (restrictToOpensHom U).modulePushforward.{u} :=
  RingedSite.Hom.modulePushforwardCompIso.{u}
    (schemeEtaleRingedHom U) (smallEtaleToOpensRingedHom U.left)

/-- Transport of `restrictToScheme` along the module-pushforward composite of
`restrictToOpensHom`. -/
noncomputable def restrictToSchemeOpensIso {U : Over S} (F : (ofOver U).Modules) :
    (Modules.restrictToScheme U).obj F ≅
      (opensToSchemeModules U.left).obj
        ((restrictToOpensHom U).modulePushforward.{u}.obj
          ((Modules.restrictFunctor (𝟙 (ofOver U))).obj F)) :=
  (Modules.RestrictToScheme.restrictionIsoBare U).app F ≪≫
    (Modules.RestrictToScheme.restrictionBare U).mapIso
      ((Modules.RestrictToScheme.identityRestrictionIso U).app F).symm ≪≫
    (opensToSchemeModules U.left).mapIso
      ((restrictToOpensPushforwardIso U).app ((Modules.restrictFunctor (𝟙 (ofOver U))).obj F))

/-- Restriction to the underlying scheme preserves zero module morphisms. -/
instance preservesZeroMorphisms (U : Over S) :
    (Modules.restrictToScheme U).PreservesZeroMorphisms := by
  constructor
  intro M N
  ext V x
  rfl

/-- The coefficient comparison identifies the scheme and restricted structure modules. -/
instance unitMap_isIso (U : Over S) : IsIso (unitMap U) :=
  (unitMapIso U).isIso_hom

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

namespace AlgebraicGeometry.AlgebraicSpace.Modules

open SheafOfModules.RingedSite


/-- The tensor-action vanishing hypothesis supplies sectionwise annihilation;
no coherence or finiteness condition on either sheaf is needed. -/
theorem idealAction_isAnnihilated {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0) :
    SheafOfModules.RingedSite.IdealSheaf.IsAnnihilated.{u + 1, u, u, u}
      (C := smallEtaleSite X) (J := smallEtaleTopology X) (O := commStructureSheaf X) (toCommSubobject I) (toComm F) := by
  apply AnnihilatedTensor.isAnnihilated_of_action_eq_zero
    (O := commStructureSheaf X) (toCommSubobject I) (toComm F)
  apply SheafOfModules.hom_ext
  exact congrArg SheafOfModules.Hom.val hF

/-- Every section of the section ideal acts as zero. -/
theorem idealAction_sections_smul_eq_zero {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0)
    (V : (smallEtaleSite X)ᵒᵖ) (a : (commStructureSheaf X).obj.obj V)
    (ha : a ∈ IdealSheaf.sections (toCommSubobject I) V) (m : F.val.obj V) :
    a • m = 0 :=
  idealAction_isAnnihilated I F hF V (x := m) (a := ⟨a, ha⟩)

/-- The explicit quotient-ring tensor action on an annihilated algebraic-space module. -/
noncomputable def annihilatedTensorPresheafAction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0) :
    AnnihilatedTensor.tensorPresheaf (O := commStructureSheaf X) (toCommSubobject I) (toComm F) ⟶
      AnnihilatedTensor.quotientModule (O := commStructureSheaf X) (toCommSubobject I) (toComm F)
        (idealAction_isAnnihilated I F hF) :=
  AnnihilatedTensor.presheafAction (O := commStructureSheaf X) (toCommSubobject I) (toComm F)
    (idealAction_isAnnihilated I F hF)

/-- Sheafification of the explicit quotient-tensor action, recast to the original
structure sheaf.  The target module is supplied with no quotient-ring structure. -/
noncomputable def annihilatedTensorSheafAction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0) :
    ofComm (AnnihilatedTensor.tensorSheaf (O := commStructureSheaf X) (toCommSubobject I) (toComm F)) ⟶ F :=
  ofCommMap (AnnihilatedTensor.sheafAction (O := commStructureSheaf X) (toCommSubobject I) (toComm F)
    (idealAction_isAnnihilated I F hF))

/-- The sheafified action sends `[a] ⊗ m` to the original scalar multiple. -/
theorem annihilatedTensorSheafAction_generator {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0)
    (V : (smallEtaleSite X)ᵒᵖ) (a : (commStructureSheaf X).obj.obj V)
    (m : F.val.obj V) :
    (annihilatedTensorSheafAction I F hF).val.app V
      (AnnihilatedTensor.sheafGenerator (O := commStructureSheaf X) (toCommSubobject I) (toComm F) V a m) = a • m :=
  AnnihilatedTensor.sheafAction_generator (O := commStructureSheaf X) (toCommSubobject I) (toComm F)
    (idealAction_isAnnihilated I F hF) V a m

/-- The explicit annihilated action is a left inverse of the actual tensor unit. -/
theorem annihilatedTensorSheafAction_unit {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) (hF : idealAction I F = 0) :
    ofCommMap (AnnihilatedTensor.unit (O := commStructureSheaf X) (toCommSubobject I) (toComm F)) ≫
      annihilatedTensorSheafAction I F hF = 𝟙 F := by
  exact congrArg ofCommMap (AnnihilatedTensor.unit_sheafAction (O := commStructureSheaf X) (toCommSubobject I)
    (toComm F) (idealAction_isAnnihilated I F hF))

/-- The quotient-tensor unit kills the ideal action for every module.  This is
scalar balancing against the sectionwise quotient projection, followed by
sheafification; no annihilation hypothesis on the original module is needed. -/
theorem idealAction_comp_annihilatedTensorUnit {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) :
    idealAction I F ≫
      ofCommMap (AnnihilatedTensor.unit (O := commStructureSheaf X)
        (toCommSubobject I) (toComm F)) = 0 := by
  sorry

/-- The actual tensor unit descended through the cokernel of the ideal action.
This comparison is defined for all modules, before imposing annihilation. -/
noncomputable def quotientByIdealToTensor {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) :
    quotientByIdeal I F ⟶
      ofComm (AnnihilatedTensor.tensorSheaf (O := commStructureSheaf X)
        (toCommSubobject I) (toComm F)) :=
  cokernel.desc (idealAction I F)
    (ofCommMap (AnnihilatedTensor.unit (O := commStructureSheaf X)
      (toCommSubobject I) (toComm F))) (idealAction_comp_annihilatedTensorUnit I F)

set_option backward.isDefEq.respectTransparency false in
/-- Descent retains the actual quotient-tensor unit. -/
@[simp]
theorem π_comp_quotientByIdealToTensor {S : Scheme.{u}} {X : AlgebraicSpace S}
    (I : IdealSubobject X) (F : X.Modules) :
    quotientByIdeal.π I F ≫ quotientByIdealToTensor I F =
      ofCommMap (AnnihilatedTensor.unit (O := commStructureSheaf X)
        (toCommSubobject I) (toComm F)) := by
  exact cokernel.π_desc _ _ _

end AlgebraicGeometry.AlgebraicSpace.Modules
