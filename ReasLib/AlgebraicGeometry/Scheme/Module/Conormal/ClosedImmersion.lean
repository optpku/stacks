module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Sheaves.Sheafify
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.ChangeOfPresentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict

/-!
# Conormal sheaves of closed immersions

This file relates the conormal sheaf of a closed immersion to the cotangent sheaf of its
kernel ideal.  It also records the canonical comparisons associated to a factorization through
an open immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open SheafOfModules.RingedSite

set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {Z U X : Scheme.{u}}

/-- The ambient sheaf of kernel-cotangent modules `I / I²` associated to a scheme morphism. -/
noncomputable def idealCotangentSheaf (j : Z ⟶ U) : U.Modules :=
  SheafOfModules.RingedSite.conormalSourceOverSource
    (J := Opens.grothendieckTopology U) (O₂ := U.sheaf)
    (O₃ := (TopCat.Sheaf.pushforward CommRingCat.{u} j.base).obj Z.sheaf)
    (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)

/-- On an open of the ambient scheme, a section of the kernel ideal maps to its cotangent
class and then to the sheafification of the sectionwise cotangent modules. -/
noncomputable def idealToCotangentApp (j : Z ⟶ U) (V : (Opens U)ᵒᵖ) :
    (RingedSpace.Hom.kernelIdealSheaf j.toShHom).val.obj V ⟶
      conormalObj (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V :=
  (SheafOfModules.RingedSite.KernelIdeal.sectionsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V).hom ≫
    ConcreteCategory.ofHom
      (Ideal.toCotangent
        (conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise maps from the kernel ideal to its cotangent sheaf commute with restriction. -/
theorem idealToCotangent_naturality (j : Z ⟶ U) {V W : (Opens U)ᵒᵖ}
    (f : V ⟶ W) :
    (RingedSpace.Hom.kernelIdealSheaf j.toShHom).val.map f ≫
        (ModuleCat.restrictScalars ((U.ringCatSheaf.obj.map f).hom)).map
          (idealToCotangentApp j W) =
      idealToCotangentApp j V ≫
        (conormalPresheaf (J := Opens.grothendieckTopology U)
          (O₂ := U.sheaf)
          (O₃ := (TopCat.Sheaf.pushforward CommRingCat.{u} j.base).obj Z.sheaf)
          (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)).map f := by
  let α := RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom
  ext x
  have hx :
      (KernelIdeal.sectionsIso α W).hom
          ((KernelIdeal.sheaf α).val.map f x) =
        ⟨(U.sheaf.obj.map f).hom ((KernelIdeal.sectionsIso α V).hom x),
          conormalIdeal_le_comap α f ((KernelIdeal.sectionsIso α V).hom x).2⟩ := by
    apply Subtype.ext
    change ((KernelIdeal.sectionsIso α W).hom
      ((KernelIdeal.sheaf α).val.map f x) : U.sheaf.obj.obj W) =
        (U.sheaf.obj.map f).hom ((KernelIdeal.sectionsIso α V).hom x)
    exact (KernelIdeal.sectionsIso_hom_coe α W _).trans
      ((ConcreteCategory.congr_hom ((KernelIdeal.ι α).val.naturality f) x).trans
        (congrArg (fun y ↦ (U.sheaf.obj.map f).hom y)
          (KernelIdeal.sectionsIso_hom_coe α V x).symm))
  change (conormalIdeal α W).toCotangent
      ((KernelIdeal.sectionsIso α W).hom ((KernelIdeal.sheaf α).val.map f x)) =
    conormalRestriction α f
      ((conormalIdeal α V).toCotangent ((KernelIdeal.sectionsIso α V).hom x))
  rw [hx]
  exact (conormalRestriction_toCotangent α f ((KernelIdeal.sectionsIso α V).hom x)).symm

/-- The morphism of module presheaves sending kernel-ideal sections to their cotangent
classes. -/
noncomputable def idealToCotangentPresheaf (j : Z ⟶ U) :
    (RingedSpace.Hom.kernelIdealSheaf j.toShHom).val ⟶
      conormalPresheaf (J := Opens.grothendieckTopology U)
        (O₂ := U.sheaf)
        (O₃ := (TopCat.Sheaf.pushforward CommRingCat.{u} j.base).obj Z.sheaf)
        (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) where
  app V := idealToCotangentApp j V
  naturality f := idealToCotangent_naturality j f

/-- The canonical morphism from the kernel ideal sheaf to its ambient cotangent sheaf. -/
noncomputable def idealToCotangent (j : Z ⟶ U) :
    RingedSpace.Hom.kernelIdealSheaf j.toShHom ⟶ idealCotangentSheaf j :=
  (asIso ((PresheafOfModules.sheafificationAdjunction
      (𝟙 U.ringCatSheaf.obj)).counit.app
        (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).inv ≫
    (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).map
      (idealToCotangentPresheaf j)

/-- The kernel-ideal-to-cotangent morphism sends a section to its class modulo the square of
the ideal. -/
theorem idealToCotangent_toCotangent (j : Z ⟶ U) (V : (Opens U)ᵒᵖ)
    (x : (RingedSpace.Hom.kernelIdealSheaf j.toShHom).val.obj V) :
    idealToCotangentApp j V x =
      Ideal.toCotangent
        (conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V)
        ((SheafOfModules.RingedSite.KernelIdeal.sectionsIso
          (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V).hom x) := rfl

/-- The adjoint-side square comparing the ambient structure map with its inverse-image
transpose. -/
theorem structureMapSquare (j : Z ⟶ U) :
    CommSq
      ((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} j.toShHom.hom.base).unit.app U.sheaf)
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)
      ((TopCat.Sheaf.pushforward CommRingCat.{u} j.toShHom.hom.base).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom))
      (𝟙 ((TopCat.Sheaf.pushforward CommRingCat.{u} j.toShHom.hom.base).obj Z.sheaf)) := by
  refine ⟨?_⟩
  simpa only [Category.comp_id, Functor.id_obj, Adjunction.homEquiv_unit,
    RingedSpace.Hom.inverseImageStructureSheafHomComm] using
    (Equiv.apply_symm_apply
      ((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} j.toShHom.hom.base).homEquiv U.sheaf Z.sheaf)
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom))

/-- The canonical comparison from the ambient ideal-cotangent sheaf to the pushforward of the
conormal sheaf. -/
noncomputable def pushforwardConormalComparison (j : Z ⟶ U) :
    idealCotangentSheaf j ⟶
      (Scheme.Modules.pushforward j).obj (Scheme.Hom.conormalSheaf j) :=
  SheafOfModules.RingedSite.Conormal.InverseImage.comparisonOverMiddle
    (J := Opens.grothendieckTopology U) (K := Opens.grothendieckTopology Z)
    (Opens.map j.toShHom.hom.base)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction
      CommRingCat.{u} j.toShHom.hom.base).unit.app U.sheaf)
    (𝟙 ((TopCat.Sheaf.pushforward CommRingCat.{u} j.toShHom.hom.base).obj Z.sheaf))
    (structureMapSquare j)

/-- The pullback comparison from the ambient ideal-cotangent sheaf to the conormal sheaf is the
mate of the pushforward comparison. -/
noncomputable def idealCotangentPullbackComparison (j : Z ⟶ U) :
    (Scheme.Modules.pullback j).obj (idealCotangentSheaf j) ⟶
      Scheme.Hom.conormalSheaf j :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (pushforwardConormalComparison j)

/-! The reverse comparison is constructed on kernel sections.  Exact inverse image of
additive sheaves identifies the pulled ambient kernel with a categorical kernel.  The
closed-embedding condition is used only to show that the source kernel inclusion lands
in this kernel; no inverse is selected from that assertion. -/

section IdealCotangentInverse

set_option backward.isDefEq.respectTransparency false

private abbrev additivePullback (j : Z ⟶ U) :=
  (Opens.map j.toShHom.hom.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology Z)

private instance additivePullback_preservesFiniteLimits (j : Z ⟶ U) :
    PreservesFiniteLimits (additivePullback j) := by
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

private instance additiveForget_preservesSheafification :
    (Opens.grothendieckTopology Z).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) where
  le := by
    intro P Q f hf
    have h := ((Opens.grothendieckTopology Z).W_iff_isLocallyBijective f).mp hf
    apply ((Opens.grothendieckTopology Z).W_iff_isLocallyBijective
      (Functor.whiskerRight f (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u}))).mpr
    constructor
    · exact ⟨fun x y hxy ↦ h.1.equalizerSieve_mem x y hxy⟩
    · exact ⟨fun x ↦ h.2.imageSieve_mem x⟩

private def additiveSourceIso (j : Z ⟶ U) :
    (additivePullback j).obj
        ((SheafOfModules.toSheaf U.ringCatSheaf).obj
          (SheafOfModules.unit U.ringCatSheaf)) ≅
      (SheafOfModules.toSheaf
        (ringSheaf (Opens.grothendieckTopology Z)
          ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf))).obj
        (SheafOfModules.unit _) :=
  ((Functor.sheafPullback.compSheafComposeIso (Opens.map j.toShHom.hom.base)
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology Z)).app U.sheaf).symm

private def sourceKernelToPulledUnit (j : Z ⟶ U) :=
  (SheafOfModules.toSheaf
      (ringSheaf (Opens.grothendieckTopology Z)
        ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf))).map
    (KernelIdeal.ι (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)) ≫
    (additiveSourceIso j).inv

/-- For a closed embedding, the source kernel inclusion is killed by the inverse image
of the ambient structure map.  This is the kernel consequence of the sheaf counit
`j⁻¹j_*𝒪_Z → 𝒪_Z` being injective. -/
theorem idealCotangentSourceKernelToPulledUnit_comp (j : Z ⟶ U) [IsClosedImmersion j] :
    sourceKernelToPulledUnit j ≫
      (additivePullback j).map ((SheafOfModules.toSheaf U.ringCatSheaf).map
        (KernelIdeal.map (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom))) = 0 :=
  sorry

private def sourceKernelToPulledKernel (j : Z ⟶ U) [IsClosedImmersion j] :=
  kernel.lift _ (sourceKernelToPulledUnit j) (idealCotangentSourceKernelToPulledUnit_comp j) ≫
    (PreservesKernel.iso (additivePullback j)
      ((SheafOfModules.toSheaf U.ringCatSheaf).map
        (KernelIdeal.map (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)))).inv ≫
    (additivePullback j).map
      (KernelIdeal.underlyingKernelIso
        (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)).inv

private def pulledKernelToPullbackCotangent (j : Z ⟶ U) :
    (additivePullback j).obj ((SheafOfModules.toSheaf U.ringCatSheaf).obj
      (RingedSpace.Hom.kernelIdealSheaf j.toShHom)) ⟶
      (SheafOfModules.toSheaf Z.ringCatSheaf).obj
        ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j)) :=
  (((Opens.map j.toShHom.hom.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology Z)).homEquiv _
        ((SheafOfModules.toSheaf Z.ringCatSheaf).obj
          ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j)))).symm
    ((SheafOfModules.toSheaf U.ringCatSheaf).map
      (idealToCotangent j ≫
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (idealCotangentSheaf j)))

private def inverseKernelSection (j : Z ⟶ U) [IsClosedImmersion j]
    (V : (Opens Z)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V) :
    ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
      ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j))).val.obj V :=
  ((sourceKernelToPulledKernel j ≫ pulledKernelToPullbackCotangent j).hom.app V)
    ((KernelIdeal.sectionsIso
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).inv x)

/-- Transport of kernel sections into the pulled cotangent sheaf is linear, kills products
of kernel sections, and commutes with restriction. -/
theorem idealCotangentInverseKernelSection_laws (j : Z ⟶ U) [IsClosedImmersion j] :
    (∀ V (r : ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.obj V)
      (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      inverseKernelSection j V (r • x) = r • inverseKernelSection j V x) ∧
    (∀ V (x y : conormalIdeal
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      inverseKernelSection j V (x * y) = 0) ∧
    (∀ {V W : (Opens Z)ᵒᵖ} (a : V ⟶ W)
      (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      inverseKernelSection j W
          ⟨(((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩ =
        (((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
          ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j))).val.map a)
            (inverseKernelSection j V x)) :=
  sorry

private def inverseKernelLinear (j : Z ⟶ U) [IsClosedImmersion j] (V : (Opens Z)ᵒᵖ) :
    conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V →ₗ[
      ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.obj V]
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j))).val.obj V where
  toFun := inverseKernelSection j V
  map_add' x y := by
    dsimp only [inverseKernelSection]
    rw [map_add]
    exact ((sourceKernelToPulledKernel j ≫ pulledKernelToPullbackCotangent j).hom.app V).hom.map_add _ _
  map_smul' := (idealCotangentInverseKernelSection_laws j).1 V

private def inverseCotangentApp (j : Z ⟶ U) [IsClosedImmersion j] (V : (Opens Z)ᵒᵖ) :
    conormalObj (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V ⟶
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j))).val.obj V :=
  ConcreteCategory.ofHom
    (Ideal.Cotangent.lift (inverseKernelLinear j V) ((idealCotangentInverseKernelSection_laws j).2.1 V))

set_option maxHeartbeats 2000000 in
private def inverseCotangentPresheaf (j : Z ⟶ U) [IsClosedImmersion j] :
    conormalPresheaf (J := Opens.grothendieckTopology Z)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) ⟶
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (idealCotangentSheaf j))).val where
  app := inverseCotangentApp j
  naturality := by
    intro V W a
    ext x
    obtain ⟨x, rfl⟩ := (conormalIdeal
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).toCotangent_surjective x
    change inverseCotangentApp j W (conormalRestriction _ a
      ((conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).toCotangent x)) = _
    exact (congrArg (fun y ↦ inverseCotangentApp j W y)
      (conormalRestriction_toCotangent
        (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) a x)).trans
      ((idealCotangentInverseKernelSection_laws j).2.2 a x)

/-- Reverse of the ambient ideal-cotangent comparison: transport kernel sections by exact
additive inverse image, descend modulo their products, sheafify and extend scalars. -/
noncomputable def idealCotangentPullbackComparisonInv (j : Z ⟶ U) [IsClosedImmersion j] :
    Scheme.Hom.conormalSheaf j ⟶
      (Scheme.Modules.pullback j).obj (idealCotangentSheaf j) :=
  ((extendRestrictAdj (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).homEquiv
    _ _).symm
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf (Opens.grothendieckTopology Z)
        ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf)).obj)).homEquiv _ _).symm
      (inverseCotangentPresheaf j))

/-- The explicit kernel-transport comparison is inverse to the canonical pullback comparison. -/
theorem idealCotangentPullbackComparison_inverse_laws (j : Z ⟶ U) [IsClosedImmersion j] :
    idealCotangentPullbackComparison j ≫ idealCotangentPullbackComparisonInv j = 𝟙 _ ∧
    idealCotangentPullbackComparisonInv j ≫ idealCotangentPullbackComparison j = 𝟙 _ :=
  sorry

/-- The kernel-transport inverse cancels the ambient-to-conormal comparison. -/
@[reassoc (attr := simp)]
theorem idealCotangentPullbackComparisonInv_comp (j : Z ⟶ U) [IsClosedImmersion j] :
    idealCotangentPullbackComparisonInv j ≫ idealCotangentPullbackComparison j = 𝟙 _ :=
  (idealCotangentPullbackComparison_inverse_laws j).2

/-- Pulling the ambient ideal-cotangent sheaf back along a closed immersion gives its conormal
sheaf. -/
theorem idealCotangentPullbackComparison_isIso
    (j : Z ⟶ U) [IsClosedImmersion j] :
    IsIso (idealCotangentPullbackComparison j) := by
  exact ⟨⟨idealCotangentPullbackComparisonInv j,
    (idealCotangentPullbackComparison_inverse_laws j).1,
    (idealCotangentPullbackComparison_inverse_laws j).2⟩⟩

end IdealCotangentInverse

/-- The canonical comparison from the pullback of the kernel ideal to the conormal sheaf. -/
noncomputable def pullbackIdealComparison (j : Z ⟶ U) :
    (Scheme.Modules.pullback j).obj
        (RingedSpace.Hom.kernelIdealSheaf j.toShHom) ⟶
      Scheme.Hom.conormalSheaf j :=
  (Scheme.Modules.pullback j).map (idealToCotangent j) ≫
    idealCotangentPullbackComparison j

section PullbackIdealInverse

set_option backward.isDefEq.respectTransparency false

private def pulledKernelToPullbackIdeal (j : Z ⟶ U) :
    (additivePullback j).obj ((SheafOfModules.toSheaf U.ringCatSheaf).obj
      (RingedSpace.Hom.kernelIdealSheaf j.toShHom)) ⟶
      (SheafOfModules.toSheaf Z.ringCatSheaf).obj
        ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom)) :=
  (((Opens.map j.toShHom.hom.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology Z)).homEquiv _
        ((SheafOfModules.toSheaf Z.ringCatSheaf).obj
          ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom)))).symm
    ((SheafOfModules.toSheaf U.ringCatSheaf).map
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        (RingedSpace.Hom.kernelIdealSheaf j.toShHom)))

private def idealInverseKernelSection (j : Z ⟶ U) [IsClosedImmersion j]
    (V : (Opens Z)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V) :
    ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
      ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).val.obj V :=
  ((sourceKernelToPulledKernel j ≫ pulledKernelToPullbackIdeal j).hom.app V)
    ((KernelIdeal.sectionsIso
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).inv x)

/-- Transport of kernel sections into the pulled ideal sheaf is linear, kills products
of kernel sections, and commutes with restriction. -/
theorem pullbackIdealInverseKernelSection_laws (j : Z ⟶ U) [IsClosedImmersion j] :
    (∀ V (r : ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.obj V)
      (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      idealInverseKernelSection j V (r • x) = r • idealInverseKernelSection j V x) ∧
    (∀ V (x y : conormalIdeal
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      idealInverseKernelSection j V (x * y) = 0) ∧
    (∀ {V W : (Opens Z)ᵒᵖ} (a : V ⟶ W)
      (x : conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V),
      idealInverseKernelSection j W
          ⟨(((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩ =
        (((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
          ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).val.map a)
            (idealInverseKernelSection j V x)) :=
  sorry

private def idealInverseKernelLinear (j : Z ⟶ U) [IsClosedImmersion j] (V : (Opens Z)ᵒᵖ) :
    conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V →ₗ[
      ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf).obj.obj V]
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).val.obj V where
  toFun := idealInverseKernelSection j V
  map_add' x y := by
    dsimp only [idealInverseKernelSection]
    rw [map_add]
    exact ((sourceKernelToPulledKernel j ≫ pulledKernelToPullbackIdeal j).hom.app V).hom.map_add _ _
  map_smul' := (pullbackIdealInverseKernelSection_laws j).1 V

private def idealInverseCotangentApp (j : Z ⟶ U) [IsClosedImmersion j] (V : (Opens Z)ᵒᵖ) :
    conormalObj (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V ⟶
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).val.obj V :=
  ConcreteCategory.ofHom
    (Ideal.Cotangent.lift (idealInverseKernelLinear j V) ((pullbackIdealInverseKernelSection_laws j).2.1 V))

set_option maxHeartbeats 2000000 in
private def idealInverseCotangentPresheaf (j : Z ⟶ U) [IsClosedImmersion j] :
    conormalPresheaf (J := Opens.grothendieckTopology Z)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) ⟶
      ((restrictionAlong (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).obj
        ((Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom))).val where
  app := idealInverseCotangentApp j
  naturality := by
    intro V W a
    ext x
    obtain ⟨x, rfl⟩ := (conormalIdeal
      (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).toCotangent_surjective x
    change idealInverseCotangentApp j W (conormalRestriction _ a
      ((conormalIdeal (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) V).toCotangent x)) = _
    exact (congrArg (fun y ↦ idealInverseCotangentApp j W y)
      (conormalRestriction_toCotangent
        (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom) a x)).trans
      ((pullbackIdealInverseKernelSection_laws j).2.2 a x)

/-- Reverse of the pullback-ideal comparison: transport kernel sections by exact
additive inverse image, descend modulo their products, sheafify and extend scalars.  Products vanish because
the ideal acts trivially after pullback to the closed subscheme. -/
noncomputable def pullbackIdealComparisonInv (j : Z ⟶ U) [IsClosedImmersion j] :
    Scheme.Hom.conormalSheaf j ⟶
      (Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom) :=
  ((extendRestrictAdj (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)).homEquiv
    _ _).symm
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf (Opens.grothendieckTopology Z)
        ((TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf)).obj)).homEquiv _ _).symm
      (idealInverseCotangentPresheaf j))

/-- The explicit ideal-valued kernel transport is inverse to the pullback-ideal comparison. -/
theorem pullbackIdealComparison_inverse_laws (j : Z ⟶ U) [IsClosedImmersion j] :
    pullbackIdealComparison j ≫ pullbackIdealComparisonInv j = 𝟙 _ ∧
    pullbackIdealComparisonInv j ≫ pullbackIdealComparison j = 𝟙 _ := sorry

/-- The canonical identification of the pulled kernel ideal with the conormal sheaf,
assembled from the quotient map and explicit kernel transport. -/
noncomputable def pullbackIdealComparisonIso (j : Z ⟶ U) [IsClosedImmersion j] :
    (Scheme.Modules.pullback j).obj (RingedSpace.Hom.kernelIdealSheaf j.toShHom) ≅
      Scheme.Hom.conormalSheaf j where
  hom := pullbackIdealComparison j
  inv := pullbackIdealComparisonInv j
  hom_inv_id := (pullbackIdealComparison_inverse_laws j).1
  inv_hom_id := (pullbackIdealComparison_inverse_laws j).2

/-- For a closed immersion, the pullback of the kernel ideal is canonically its conormal
sheaf. -/
theorem pullbackIdealComparison_isIso
    (j : Z ⟶ U) [IsClosedImmersion j] :
    IsIso (pullbackIdealComparison j) := (pullbackIdealComparisonIso j).isIso_hom

end PullbackIdealInverse

/-- For a closed immersion, its pushed-forward conormal sheaf is canonically the ambient
kernel-cotangent sheaf. -/
theorem pushforwardConormalComparison_isIso
    (j : Z ⟶ U) [IsClosedImmersion j] :
    IsIso (pushforwardConormalComparison j) := sorry

/-- The conormal comparison induced by a factorization `i = j ≫ k`, written as a map from the
conormal sheaf of `i` to that of `j`. -/
noncomputable def factorizationConormalComparison
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i) :
    Scheme.Hom.conormalSheaf i ⟶ Scheme.Hom.conormalSheaf j :=
  (Scheme.Modules.pullbackId Z).inv.app (Scheme.Hom.conormalSheaf i) ≫
    map (f := 𝟙 Z) (i := j) (i' := i) (g := k) ⟨by simpa [h]⟩

/-- Factoring an immersion through an open immersion does not change its conormal sheaf. -/
theorem factorizationConormalComparison_isIso
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    IsIso (factorizationConormalComparison i j k h) := sorry

/-- The inverse-image structure-sheaf map of an open immersion is an isomorphism. -/
theorem openImmersionStructureMap_isIso
    (k : U ⟶ X) [H : IsOpenImmersion k] :
    IsIso (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) := by
  let stalkIso (x : U) :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom) := by
    let gamma0 :=
      (TopCat.Presheaf.stalkPullbackIso CommRingCat k.base X.presheaf x).hom
    let gamma1 :=
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
          ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf))
    let gamma2 :=
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf).hom
    let gamma :=
      gamma0 ≫ gamma1 ≫ gamma2
    have gamma0_isIso : IsIso gamma0 := by
      dsimp only [gamma0]
      infer_instance
    have gamma1_isIso : IsIso gamma1 := by
      dsimp only [gamma1]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat _
    have gamma2_isIso : IsIso gamma2 := by
      dsimp only [gamma2]
      infer_instance
    have gamma01_isIso : IsIso (gamma0 ≫ gamma1) :=
      IsIso.comp_isIso' (f := gamma0) (h := gamma1) gamma0_isIso gamma1_isIso
    have gamma_isIso : IsIso gamma := by
      change IsIso ((gamma0 ≫ gamma1) ≫ gamma2)
      exact IsIso.comp_isIso' (f := gamma0 ≫ gamma1) (h := gamma2)
        gamma01_isIso gamma2_isIso
    have gamma_comp :
        gamma ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
          (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom =
            k.stalkMap x := by
      let alpha := RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom
      let constructedAdj :=
        CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
          (Opens.map k.toShHom.hom.base) CommRingCat
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology U)
      have hsheaf :
          constructedAdj.unit.app X.sheaf ≫
              (TopCat.Sheaf.pushforward CommRingCat k.base).map
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫ alpha) =
            RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom := by
        dsimp only [alpha, constructedAdj]
        rw [Functor.map_comp]
        erw [← Category.assoc]
        dsimp only [TopCat.Sheaf.pullbackIso,
          CategoryTheory.Adjunction.leftAdjointUniq_inv_app]
        erw [Adjunction.unit_leftAdjointUniq_hom_app]
        change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k.base).homEquiv
          X.sheaf U.sheaf)
            (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) =
              RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom
        exact Equiv.apply_symm_apply
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k.base).homEquiv
            X.sheaf U.sheaf)
          (RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom)
      have stalkPushforward_naturality
          {F G : TopCat.Presheaf CommRingCat U} (phi : F ⟶ G) :
          F.stalkPushforward CommRingCat k.base x ≫
              (TopCat.Presheaf.stalkFunctor CommRingCat x).map phi =
            (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map
                ((TopCat.Presheaf.pushforward CommRingCat k.base).map phi) ≫
              G.stalkPushforward CommRingCat k.base x := by
        apply TopCat.Presheaf.stalk_hom_ext
          ((TopCat.Presheaf.pushforward CommRingCat k.base).obj F)
        intro V hx
        rw [TopCat.Presheaf.stalkPushforward_germ_assoc]
        erw [TopCat.Presheaf.stalkFunctor_map_germ]
        erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
        erw [TopCat.Presheaf.stalkPushforward_germ]
        change phi.app (Opposite.op ((Opens.map k.base).obj V)) ≫ _ =
          phi.app (Opposite.op ((Opens.map k.base).obj V)) ≫ _
        rfl
      have htail :
          gamma2 ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map alpha.hom =
            (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                alpha).hom) := by
        dsimp only [gamma2]
        exact ((TopCat.Presheaf.stalkFunctor CommRingCat x).map_comp _ _).symm
      have htail' :
          gamma1 ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                alpha).hom) =
            (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
                  ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                  alpha).hom) := by
        dsimp only [gamma1]
        exact ((TopCat.Presheaf.stalkFunctor CommRingCat x).map_comp _ _).symm
      dsimp only [gamma]
      simp only [Category.assoc]
      change gamma0 ≫ gamma1 ≫ gamma2 ≫
          (TopCat.Presheaf.stalkFunctor CommRingCat x).map alpha.hom = k.stalkMap x
      erw [htail]
      erw [htail']
      dsimp only [gamma0, TopCat.Presheaf.stalkPullbackIso,
        TopCat.Presheaf.stalkPullbackHom]
      simp only [Category.assoc]
      erw [stalkPushforward_naturality]
      have hpresheaf := congrArg (fun phi ↦ phi.hom) hsheaf
      dsimp only [constructedAdj] at hpresheaf
      change
        (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat k.base).unit.app
              X.presheaf ≫
            (TopCat.Presheaf.pushforward CommRingCat k.base).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
                  ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                  alpha).hom) = k.toShHom.hom.c at hpresheaf
      let beta0 :=
        (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat k.base).unit.app
          X.presheaf
      let beta1 :=
        (TopCat.Presheaf.pushforward CommRingCat k.base).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
              ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
            ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
              alpha).hom)
      let rho := U.presheaf.stalkPushforward CommRingCat k.base x
      change beta0 ≫ beta1 = k.toShHom.hom.c at hpresheaf
      change
        (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta0 ≫
            (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta1 ≫ rho =
          (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map k.toShHom.hom.c ≫ rho
      calc
        _ = ((TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta0 ≫
              (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta1) ≫ rho :=
          (Category.assoc _ _ _).symm
        _ = (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map
              (beta0 ≫ beta1) ≫ rho := by
          rw [(TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map_comp]
        _ = _ := by
          rw [hpresheaf]
          rfl
    have gamma_comp_isIso :
        IsIso (gamma ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
          (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom) := by
      rw [gamma_comp]
      exact inferInstanceAs (IsIso (k.toLRSHom.stalkMap x))
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ gamma
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom)
      gamma_isIso gamma_comp_isIso
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) stalkIso

/-- The structure-sheaf presentation isomorphism induced by a factorization through an open
immersion. -/
noncomputable def factorizationPresentationIso
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsOpenImmersion k] :
    (TopCat.Sheaf.pullback CommRingCat.{u} i.toShHom.hom.base).obj X.sheaf ≅
      (TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf :=
  (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun f : Z ⟶ X ↦ f.toShHom.hom.base) h)).symm.app X.sheaf ≪≫
    (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
      j.toShHom.hom.base k.toShHom.hom.base).symm.app X.sheaf ≪≫
    (TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).mapIso
      (@asIso _ _ _ _
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom)
        (openImmersionStructureMap_isIso k))

/-- The factorization presentation isomorphism intertwines the two inverse-image structure-sheaf
maps. -/
theorem factorizationPresentationIso_hom_comp
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsOpenImmersion k] :
    (factorizationPresentationIso i j k h).hom ≫
        RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom =
      RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom := sorry

/-- The explicit comparison in the reverse direction for a closed immersion factored through
an open immersion. -/
noncomputable def factorizationConormalComparisonInv
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    Scheme.Hom.conormalSheaf j ⟶ Scheme.Hom.conormalSheaf i :=
  SheafOfModules.RingedSite.Conormal.ChangeOfPresentation.comparisonInv
    (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom)
    (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom)
    (factorizationPresentationIso i j k h)
    (factorizationPresentationIso_hom_comp i j k h)

/-- The factorization comparison followed by its explicit reverse is the identity. -/
theorem factorizationConormalComparison_hom_inv_id
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    factorizationConormalComparison i j k h ≫
      factorizationConormalComparisonInv i j k h = 𝟙 _ := sorry

/-- The explicit reverse followed by the factorization comparison is the identity. -/
theorem factorizationConormalComparison_inv_hom_id
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    factorizationConormalComparisonInv i j k h ≫
      factorizationConormalComparison i j k h = 𝟙 _ := sorry

/-- Factoring a closed immersion through an open immersion gives an explicit isomorphism of
conormal sheaves. -/
noncomputable def factorizationConormalComparisonIso
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    Scheme.Hom.conormalSheaf i ≅ Scheme.Hom.conormalSheaf j where
  hom := factorizationConormalComparison i j k h
  inv := factorizationConormalComparisonInv i j k h
  hom_inv_id := factorizationConormalComparison_hom_inv_id i j k h
  inv_hom_id := factorizationConormalComparison_inv_hom_id i j k h

/-- In a closed-then-open factorization, the conormal sheaf and the pullback of the kernel ideal
are canonically joined to the closed-immersion conormal sheaf by invertible comparison maps. -/
theorem factorizationPullbackComparisons
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    IsIso (factorizationConormalComparison i j k h) ∧
      IsIso (pullbackIdealComparison j) :=
  ⟨factorizationConormalComparison_isIso i j k h,
    pullbackIdealComparison_isIso j⟩

/-- In a closed-then-open factorization, the pushed-forward conormal sheaf and the ambient
kernel-cotangent sheaf are canonically joined to the pushed-forward closed-immersion conormal
sheaf by invertible comparison maps. -/
theorem factorizationPushforwardComparisons
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsImmersion i] [IsClosedImmersion j] [IsOpenImmersion k] :
    IsIso ((Scheme.Modules.pushforward j).map
      (factorizationConormalComparison i j k h)) ∧
      IsIso (pushforwardConormalComparison j) :=
  ⟨((Scheme.Modules.pushforward j).mapIso
      (factorizationConormalComparisonIso i j k h)).isIso_hom,
    pushforwardConormalComparison_isIso j⟩

end AlgebraicGeometry.Scheme.Hom.Conormal
