module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubsetExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Restrict
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.Topology.Sheaves.Ring.Pullback
public import ReasLib.Topology.Sheaf.ExtensionByInitial
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Extension by zero for modules on open subspaces

This file owns the underived lower-shriek functor for an open subspace of a ringed space.  It
separates the generic module-sheaf extension-by-zero construction from the change-of-rings
comparison which identifies the restricted ringed-space structure sheaf with the ambient pullback.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- Forgetting commutativity preserves sheafification on an open subspace:
local injectivity and local surjectivity depend only on the underlying maps. -/
theorem OpenSubspace.preservesSheafificationForgetCommRing
    (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u}) := by
  let J := Opens.grothendieckTopology (TopCat.of U)
  letI : J.WEqualsLocallyBijective CommRingCat.{u} := inferInstance
  letI : J.WEqualsLocallyBijective RingCat.{u} := inferInstance
  constructor
  intro P Q f hf
  change J.W (Functor.whiskerRight f (forget₂ CommRingCat RingCat))
  rw [J.W_iff_isLocallyBijective] at hf ⊢
  refine ⟨(Presheaf.isLocallyInjective_forget_iff J _).mp ?_,
    (Presheaf.isLocallySurjective_iff_whisker_forget J _).mpr ?_⟩
  · exact (Presheaf.isLocallyInjective_forget_iff J f).mpr hf.1
  · exact (Presheaf.isLocallySurjective_iff_whisker_forget J f).mp hf.2

/-- The category of module sheaves over the pullback of `X`'s ring sheaf to the open subspace
`U`.  This is the ambient-pullback model for modules on `X|_U`. -/
abbrev pullbackModuleCategory
    (X : RingedSpace.{u}) (U : Opens X.carrier) :=
  SheafOfModules
    ((TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X))

/-- The canonical identification of the structure ring sheaf on `X|_U` with the pullback of the
structure ring sheaf on `X`. -/
noncomputable abbrev openSubspaceRingSheafIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding) ≅
      (TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X) :=
  (U.isOpenEmbedding.sheafPullbackIso RingCat).symm.app X.ringCatSheaf

/-- The change-of-rings bridge from intrinsic `𝒪_U`-modules to modules over the pullback model
of the ambient structure sheaf. -/
noncomputable abbrev OpenSubspace.restrictionAlongRingSheafIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    openSubspaceModuleCategory X U ⥤ pullbackModuleCategory X U :=
  SheafOfModules.restrictScalars (openSubspaceRingSheafIso X U).inv

namespace OpenSubspace

/-- The canonical equivalence between intrinsic modules on `X|_U` and modules over the pullback
of the ambient structure sheaf to `U`. -/
noncomputable def moduleEquivalence
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    openSubspaceModuleCategory X U ≌ pullbackModuleCategory X U :=
  SheafOfModules.Restriction.equivalenceOfIso (openSubspaceRingSheafIso X U)

/-- The open-subspace pullback unit followed by the inverse structure-sheaf comparison is the
structure-sheaf map of the open immersion `X|_U ⟶ X`. -/
theorem pullbackUnit_comp_ringSheafIso_inv
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat U.inclusion').unit.app
          X.ringCatSheaf ≫
        (TopCat.Sheaf.pushforward RingCat U.inclusion').map
          (openSubspaceRingSheafIso X U).inv =
      RingedSpace.Hom.toRingCatSheafHom (X.ofRestrict U.isOpenEmbedding) := by
  apply Sheaf.hom_ext
  exact (SheafOfModules.OpenSubset.Restriction.openEmbeddingCounitEq U X.ringCatSheaf).symm

/-- Restriction to the intrinsic open subspace is the generic open-subset restriction followed
by the inverse of `moduleEquivalence`. -/
noncomputable def restrictionIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    SheafOfModules.OpenSubset.Restriction.functor U X.ringCatSheaf ⋙
        (moduleEquivalence X U).inverse ≅
      moduleRestrictionToOpen X U :=
  (SheafOfModules.pullbackIsoOfIso
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat U.inclusion').unit.app
      X.ringCatSheaf)
    (RingedSpace.Hom.toRingCatSheafHom (X.ofRestrict U.isOpenEmbedding))
    (openSubspaceRingSheafIso X U).symm
    (pullbackUnit_comp_ringSheafIso_inv X U)).symm

end OpenSubspace

set_option backward.isDefEq.respectTransparency false in
/-- On underlying additive sheaves, intrinsic module restriction is ordinary restriction. -/
noncomputable def OpenSubspace.restrictionToSheafIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    moduleRestrictionToOpen X U ⋙
        SheafOfModules.toSheaf (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)) ≅
      SheafOfModules.toSheaf X.ringCatSheaf ⋙
        U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} := by
  let e :=
    Functor.isoWhiskerRight
        (SheafOfModules.OpenSubset.Restriction.openEmbeddingIso U X.ringCatSheaf)
        (OpenSubspace.moduleEquivalence X U).inverse ≪≫
      OpenSubspace.restrictionIso X U
  exact (Functor.isoWhiskerRight e
    (SheafOfModules.toSheaf
      (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)))).symm

/-- The change-of-rings bridge for an open subspace is additive. -/
private instance restrictionAlongRingSheafIso_additive
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (OpenSubspace.restrictionAlongRingSheafIso X U).Additive := by
  constructor
  intro M N f g
  ext W m
  rfl

/-- The change-of-rings bridge for an open subspace preserves finite limits. -/
private instance restrictionAlongRingSheafIso_preservesFiniteLimits
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    PreservesFiniteLimits (OpenSubspace.restrictionAlongRingSheafIso X U) := by
  change PreservesFiniteLimits (OpenSubspace.moduleEquivalence X U).functor
  infer_instance

/-- The change-of-rings bridge for an open subspace preserves finite colimits. -/
private instance restrictionAlongRingSheafIso_preservesFiniteColimits
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    PreservesFiniteColimits (OpenSubspace.restrictionAlongRingSheafIso X U) := by
  change PreservesFiniteColimits (OpenSubspace.moduleEquivalence X U).functor
  infer_instance

/-- Extension by zero from the ambient-pullback model of module sheaves on `U` to module sheaves
on `X`. -/
abbrev pulledBackModuleSheafExtensionByZeroFromOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    pullbackModuleCategory X U ⥤ RingedSpace.Modules X :=
  SheafOfModules.OpenSubset.ExtensionByZero.functor U (RingedSpace.ringCatSheaf X)

set_option backward.isDefEq.respectTransparency false in
/-- Generic module-sheaf extension by zero preserves finite limits in the ambient pullback
model. -/
private instance pulledBackModuleSheafExtensionByZeroFromOpen_preservesFiniteLimits
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    PreservesFiniteLimits (pulledBackModuleSheafExtensionByZeroFromOpen X U) := by
  letI : PreservesFiniteLimits
      (TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{u}) U) :=
    (TopCat.Sheaf.ExtensionByInitial.AddCommGrp.exact U).1
  letI : PreservesFiniteLimits
      (pulledBackModuleSheafExtensionByZeroFromOpen X U ⋙
        SheafOfModules.toSheaf X.ringCatSheaf) := by
    change PreservesFiniteLimits
      (SheafOfModules.toSheaf
          ((TopCat.Sheaf.pullback RingCat U.inclusion').obj X.ringCatSheaf) ⋙
        TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{u}) U)
    exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ inferInstance
      (TopCat.Sheaf.ExtensionByInitial.AddCommGrp.exact U).1
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf X.ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
/-- Generic module-sheaf extension by zero preserves finite colimits in the ambient pullback
model, as detected by the underlying additive sheaf. -/
private instance pulledBackModuleSheafExtensionByZeroFromOpen_preservesFiniteColimits
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    PreservesFiniteColimits (pulledBackModuleSheafExtensionByZeroFromOpen X U) := by
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  haveI : PreservesColimits T := SheafOfModules.toSheaf_preservesColimits X.ringCatSheaf
  haveI : PreservesFiniteColimits T := PreservesColimits.preservesFiniteColimits T
  haveI : PreservesColimits
      (SheafOfModules.toSheaf
        ((TopCat.Sheaf.pullback RingCat U.inclusion').obj X.ringCatSheaf)) :=
    SheafOfModules.toSheaf_preservesColimits _
  haveI : PreservesFiniteColimits
      (SheafOfModules.toSheaf
        ((TopCat.Sheaf.pullback RingCat U.inclusion').obj X.ringCatSheaf)) :=
    PreservesColimits.preservesFiniteColimits _
  haveI : PreservesFiniteColimits
      (TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{u}) U) :=
    (TopCat.Sheaf.ExtensionByInitial.AddCommGrp.exact U).2
  haveI : PreservesFiniteColimits
      (pulledBackModuleSheafExtensionByZeroFromOpen X U ⋙ T) := by
    change PreservesFiniteColimits
      (SheafOfModules.toSheaf
        ((TopCat.Sheaf.pullback RingCat U.inclusion').obj X.ringCatSheaf) ⋙
          TopCat.Sheaf.ExtensionByInitial.functor (C := AddCommGrpCat.{u}) U)
    exact comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_reflects_of_preserves _ T

/-- Generic module-sheaf extension by zero is additive in the ambient pullback model. -/
private instance pulledBackModuleSheafExtensionByZeroFromOpen_additive
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (pulledBackModuleSheafExtensionByZeroFromOpen X U).Additive :=
  (rightExactFunctor_le_additiveFunctor _ _) _
    ((rightExactFunctor_iff _).mpr
      (pulledBackModuleSheafExtensionByZeroFromOpen_preservesFiniteColimits X U))

/-- The intrinsic extension-by-zero functor `j_! : Mod(𝒪_U) ⥤ Mod(𝒪_X)` for the open immersion
`j : U ↪ X`. -/
@[stacks 00A4 "sheaf of modules extension by zero"]
noncomputable abbrev moduleExtensionByZeroFromOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    openSubspaceModuleCategory X U ⥤ RingedSpace.Modules X :=
  OpenSubspace.restrictionAlongRingSheafIso X U ⋙
    pulledBackModuleSheafExtensionByZeroFromOpen X U

/-- Extension by zero from an open subspace is additive. -/
instance OpenSubspace.ExtensionByZero.additive
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (moduleExtensionByZeroFromOpen X U).Additive := by
  dsimp only [moduleExtensionByZeroFromOpen]
  infer_instance

/-- Extension by zero from an open subspace preserves finite limits. -/
@[stacks 01AK "module lower shriek preserves finite limits"]
instance OpenSubspace.ExtensionByZero.preservesFiniteLimits
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    PreservesFiniteLimits (moduleExtensionByZeroFromOpen X U) := by
  dsimp only [moduleExtensionByZeroFromOpen]
  infer_instance

/-- Extension by zero from an open subspace preserves finite colimits. -/
@[stacks 01AK "module lower shriek preserves finite colimits"]
instance OpenSubspace.ExtensionByZero.preservesFiniteColimits
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    PreservesFiniteColimits (moduleExtensionByZeroFromOpen X U) := by
  dsimp only [moduleExtensionByZeroFromOpen]
  infer_instance

/-- The intrinsic extension-by-zero functor on `𝒪_U`-modules is left adjoint to restriction to
the open subspace `U`. -/
@[stacks 00A5 "sheaf of modules extension-restriction adjunction"]
noncomputable def OpenSubspace.ExtensionByZero.adjunction
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    moduleExtensionByZeroFromOpen X U ⊣ moduleRestrictionToOpen X U :=
  (((OpenSubspace.moduleEquivalence X U).toAdjunction.comp
      (SheafOfModules.OpenSubset.ExtensionByZero.adjunction U X.ringCatSheaf)).ofNatIsoRight
    (OpenSubspace.restrictionIso X U))

namespace OpenSubspace.ExtensionByZero

/-- Intrinsic extension by zero from an open subspace is fully faithful. -/
@[stacks 00A5 "intrinsic module extension by zero is fully faithful"]
noncomputable def fullyFaithful
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (moduleExtensionByZeroFromOpen X U).FullyFaithful :=
  (OpenSubspace.moduleEquivalence X U).fullyFaithfulFunctor.comp
    (SheafOfModules.OpenSubset.ExtensionByZero.fullyFaithful U X.ringCatSheaf)

/-- The inverse of the intrinsic extension-restriction unit is the explicit preimage of
its counit. In particular, this map is specified before any `IsIso` certificate is used. -/
noncomputable def unitInv
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) :
    (moduleRestrictionToOpen X U).obj ((moduleExtensionByZeroFromOpen X U).obj F) ⟶ F :=
  (fullyFaithful X U).preimage
    ((adjunction X U).counit.app ((moduleExtensionByZeroFromOpen X U).obj F))

set_option backward.isDefEq.respectTransparency false in
/-- The first inverse law uses the triangle identity and the specified preimage. -/
theorem unit_comp_unitInv
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) :
    (adjunction X U).unit.app F ≫ unitInv X U F = 𝟙 F := by
  apply (fullyFaithful X U).map_injective
  have hmap : (moduleExtensionByZeroFromOpen X U).map (unitInv X U F) =
      (adjunction X U).counit.app ((moduleExtensionByZeroFromOpen X U).obj F) :=
    (fullyFaithful X U).map_preimage _
  calc
    _ = (moduleExtensionByZeroFromOpen X U).map ((adjunction X U).unit.app F) ≫
        (moduleExtensionByZeroFromOpen X U).map (unitInv X U F) :=
      (moduleExtensionByZeroFromOpen X U).map_comp _ _
    _ = (moduleExtensionByZeroFromOpen X U).map ((adjunction X U).unit.app F) ≫
        (adjunction X U).counit.app ((moduleExtensionByZeroFromOpen X U).obj F) :=
      congrArg ((moduleExtensionByZeroFromOpen X U).map ((adjunction X U).unit.app F) ≫ ·) hmap
    _ = 𝟙 _ := (adjunction X U).left_triangle_components F
    _ = (moduleExtensionByZeroFromOpen X U).map (𝟙 F) :=
      ((moduleExtensionByZeroFromOpen X U).map_id F).symm

set_option backward.isDefEq.respectTransparency false in
/-- The other inverse law follows from unit naturality and the right triangle identity. -/
theorem unitInv_comp_unit
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) :
    unitInv X U F ≫ (adjunction X U).unit.app F = 𝟙 _ := by
  have h := (adjunction X U).unit.naturality (unitInv X U F)
  change unitInv X U F ≫ (adjunction X U).unit.app F =
    (adjunction X U).unit.app _ ≫
      (moduleRestrictionToOpen X U).map
        ((moduleExtensionByZeroFromOpen X U).map (unitInv X U F)) at h
  dsimp only [unitInv] at h
  erw [(fullyFaithful X U).map_preimage] at h
  exact h.trans ((adjunction X U).right_triangle_components _)

/-- The intrinsic extension-restriction unit, with its inverse given by `unitInv`. -/
noncomputable def unitIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) :
    F ≅ (moduleRestrictionToOpen X U).obj ((moduleExtensionByZeroFromOpen X U).obj F) where
  hom := (adjunction X U).unit.app F
  inv := unitInv X U F
  hom_inv_id := unit_comp_unitInv X U F
  inv_hom_id := unitInv_comp_unit X U F

/-- The unit of intrinsic extension by zero followed by restriction is an isomorphism. -/
instance unitIsIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    IsIso (adjunction X U).unit := by
  have (F : openSubspaceModuleCategory X U) :
      IsIso ((adjunction X U).unit.app F) := (unitIso X U F).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Every component of the extension-restriction unit is an isomorphism. -/
@[stacks 00A5 "module extension-restriction unit component"]
instance unitAppIsIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) :
    IsIso ((adjunction X U).unit.app F) := by
  letI := unitIsIso X U
  infer_instance

/-- Intrinsic extension by zero from an open subspace is full. -/
noncomputable instance full
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (moduleExtensionByZeroFromOpen X U).Full :=
  (fullyFaithful X U).full

/-- Intrinsic extension by zero from an open subspace is faithful. -/
noncomputable instance faithful
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (moduleExtensionByZeroFromOpen X U).Faithful :=
  (fullyFaithful X U).faithful

/-- The intrinsic extension has zero stalk away from its open subspace. -/
theorem stalk_isZero_of_not_mem
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : openSubspaceModuleCategory X U) {x : X} (hx : x ∉ U) :
    IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj
      ((moduleExtensionByZeroFromOpen X U).obj F)) := by
  exact SheafOfModules.OpenSubset.ExtensionByZero.stalk_isZero_of_not_mem U X.ringCatSheaf
    ((OpenSubspace.restrictionAlongRingSheafIso X U).obj F) hx

set_option backward.isDefEq.respectTransparency false in
/-- On the open subspace, the counit of extension by zero is an isomorphism on stalks. -/
theorem counit_stalk_isIso_of_mem
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (M : X.Modules) {x : X} (hx : x ∈ U) :
    IsIso ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map
      ((adjunction X U).counit.app M)) := by
  let f := (adjunction X U).counit.app M
  haveI : IsIso ((moduleRestrictionToOpen X U).map f) :=
    isIso_of_hom_comp_eq_id ((adjunction X U).unit.app
      ((moduleRestrictionToOpen X U).obj M))
      ((adjunction X U).right_triangle_components M)
  haveI : IsIso ((SheafOfModules.toSheaf
      (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding))).map
        ((moduleRestrictionToOpen X U).map f)) := inferInstance
  haveI : IsIso ((moduleRestrictionToOpen X U ⋙ SheafOfModules.toSheaf
      (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding))).map f) := by
    change IsIso ((SheafOfModules.toSheaf
      (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding))).map
        ((moduleRestrictionToOpen X U).map f))
    infer_instance
  let φ := (SheafOfModules.toSheaf X.ringCatSheaf).map f
  haveI : IsIso ((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).map φ) := by
    change IsIso ((SheafOfModules.toSheaf X.ringCatSheaf ⋙
      U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).map f)
    erw [← NatIso.naturality_1 (OpenSubspace.restrictionToSheafIso X U) f]
    infer_instance
  haveI : IsIso ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').map φ) := by
    rw [← NatIso.naturality_1
      (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).symm φ]
    infer_instance
  let y : U := ⟨x, hx⟩
  let e₁ := TopCat.Sheaf.stalkPullbackIso U.inclusion'
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      ((moduleExtensionByZeroFromOpen X U).obj ((moduleRestrictionToOpen X U).obj M))) y
  let e₂ := TopCat.Sheaf.stalkPullbackIso U.inclusion'
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) y
  let g := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
    (((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').map φ).hom)
  haveI : IsIso g := by
    dsimp only [g]
    infer_instance
  have hg : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom =
      e₁.hom ≫ g ≫ e₂.inv := by
    apply (cancel_mono e₂.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hn := TopCat.Sheaf.stalkPullbackIso_hom_naturality U.inclusion' φ y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom ≫ e₂.hom =
      e₁.hom ≫ g at hn
    exact hn
  haveI : IsIso ((forget₂ (ModuleCat (X.ringCatSheaf.presheaf.stalk x)) AddCommGrpCat.{u}).map
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map f)) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom)
    rw [hg]
    infer_instance
  exact isIso_of_reflects_iso _
    (forget₂ (ModuleCat (X.ringCatSheaf.presheaf.stalk x)) AddCommGrpCat.{u})

end OpenSubspace.ExtensionByZero

end AlgebraicGeometry.RingedSpace
