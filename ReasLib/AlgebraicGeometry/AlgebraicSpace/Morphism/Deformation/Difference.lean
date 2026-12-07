module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveThickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Supported
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Differences and conormal factorizations for first-order thickenings

The ordered difference of two lifted structure maps is compared with the composite
of restriction, a relative derivation, and the first-order conormal inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open Sheaf.InternalModule RingedSite.ToposHom
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

/-- The inverse-image form of `(a')^♯ - (b')^♯` on `X_spaces,étale`. -/
def structureMapDifference {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY) :
    (forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY) ⟶
      (forgetSpacesRing X).obj (closedStructureSheaf iX) :=
  (forgetSpacesRing X).map (structureMap_transported iX iY a a' ha') -
    (forgetSpacesRing X).map (structureMap_transported iX iY a b' hb')

/-- The transported additive difference is the first structure map minus the second. -/
theorem structureMapDifference_eq {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY) :
    structureMapDifference iX iY a a' b' ha' hb' =
      (forgetSpacesRing X).map (structureMap_transported iX iY a a' ha') -
        (forgetSpacesRing X).map (structureMap_transported iX iY a b' hb') :=
  rfl

/-- Sectionwise values of `(a')^♯ - (b')^♯` on `X_spaces,étale`. -/
def structureMapDifference_apply {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY)
    (V : (spacesEtaleSite X)ᵒᵖ)
    (x : (inverseImageClosedStructureSheaf a iY).obj.obj V) :
    (closedStructureSheaf iX).obj.obj V :=
  (structureMap_transported iX iY a a' ha').hom.app V x -
    (structureMap_transported iX iY a b' hb').hom.app V x

/-- The value of the transported difference on a section is the difference of the two values. -/
theorem structureMapDifference_apply_eq {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY)
    (V : (spacesEtaleSite X)ᵒᵖ)
    (x : (inverseImageClosedStructureSheaf a iY).obj.obj V) :
    structureMapDifference_apply iX iY a a' b' ha' hb' V x =
      (structureMap_transported iX iY a a' ha').hom.app V x -
        (structureMap_transported iX iY a b' hb').hom.app V x :=
  rfl

/-- The additive difference of `(a')^♯` and `(b')^♯`, restricted to `X_étale`. -/
def structureMapDifference_restrict {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY) :
    (EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY)) ⟶
      (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj (closedStructureSheaf iX)) :=
  (EtaleAdditive.restriction X).map (structureMapDifference iX iY a a' b' ha' hb')

/-- The difference on the small étale site is the restriction of the transported difference. -/
theorem structureMapDifference_restrict_eq {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    (ha' : iX ≫ a' = a ≫ iY) (hb' : iX ≫ b' = a ≫ iY) :
    structureMapDifference_restrict iX iY a a' b' ha' hb' =
      (EtaleAdditive.restriction X).map (structureMapDifference iX iY a a' b' ha' hb') :=
  rfl

/-- The first-order action `I ⊗ I ⟶ I` followed by the identity on `I` vanishes. -/
theorem firstOrderIdealAction_comp_id {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    Modules.idealAction (Hom.idealSheafSubobject i) (Hom.idealSheaf i) ≫
      𝟙 (Hom.idealSheaf i) = 0 :=
  by
    rw [Category.comp_id]
    exact IsFirstOrderThickening.square_zero

/-- The inverse of `I ⟶ I/I²` on a first-order thickening, as cokernel descent of the
identity along the vanishing action `I ⊗ I ⟶ I`. -/
def firstOrderQuotientInv {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) ⟶
      Hom.idealSheaf i :=
  cokernel.desc
    (Modules.idealAction (Hom.idealSheafSubobject i) (Hom.idealSheaf i))
    (𝟙 (Hom.idealSheaf i)) (firstOrderIdealAction_comp_id i)

/-- The inverse conormal quotient map is the cokernel descent of the identity on the ideal. -/
theorem firstOrderQuotientInv_eq {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    firstOrderQuotientInv i =
      cokernel.desc
        (Modules.idealAction (Hom.idealSheafSubobject i) (Hom.idealSheaf i))
        (𝟙 (Hom.idealSheaf i)) (firstOrderIdealAction_comp_id i) :=
  rfl

/-- Cokernel descent is a left inverse to the first-order quotient. -/
@[simp] theorem firstOrderQuotient_pi_inv {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    cokernel.π (Modules.idealAction (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
      firstOrderQuotientInv i = 𝟙 _ := by
  simp [firstOrderQuotientInv]

/-- The cokernel descent of the identity is a right inverse to its projection. -/
private theorem cokernel_desc_id_rightInv {C : Type*} [Category C]
    [HasZeroMorphisms C] {A B : C} (g : A ⟶ B) [HasCokernel g]
    (h : g ≫ 𝟙 B = 0) :
    cokernel.desc g (𝟙 B) h ≫ cokernel.π g = 𝟙 _ := by
  apply (cancel_epi (cokernel.π g)).1
  simp [← Category.assoc]

/-- Cokernel descent is also a right inverse to the first-order quotient. -/
@[simp] theorem firstOrderQuotient_inv_pi {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    firstOrderQuotientInv i ≫
      cokernel.π (Modules.idealAction (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) =
        𝟙 _ :=
  cokernel_desc_id_rightInv _ (firstOrderIdealAction_comp_id i)

/-- The module inclusion `I/I² ⟶ 𝒪` of a first-order thickening. -/
def firstOrderIdealIncl {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) ⟶
      SheafOfModules.unit (structureSheaf X) :=
  firstOrderQuotientInv i ≫ Hom.idealSheafι i

/-- The conormal quotient inclusion is the quotient inverse followed by the ideal inclusion. -/
theorem firstOrderIdealIncl_eq {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    firstOrderIdealIncl i = firstOrderQuotientInv i ≫ Hom.idealSheafι i :=
  rfl

/-- The first-order inclusion is killed by the actual defining ideal map. -/
theorem firstOrderIdealIncl_comp_map {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    firstOrderIdealIncl i ≫ Hom.idealSheafMap i = 0 := by
  unfold firstOrderIdealIncl
  rw [Category.assoc]
  change firstOrderQuotientInv i ≫
    ((kernelSubobject (Hom.idealSheafMap i)).arrow ≫ Hom.idealSheafMap i) = 0
  rw [kernelSubobject_arrow_comp, comp_zero]

/-- The quotient inclusion is itself a kernel of the defining ideal map.  The
quotient and the ideal are identified by the two explicit inverse laws for
`firstOrderQuotientInv`; the remaining kernel factorisation is the canonical
one through `Hom.idealSheafSubobject`. -/
def firstOrderIdealInclIsKernel {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    [IsFirstOrderThickening i] :
    IsLimit (KernelFork.ofι (firstOrderIdealIncl i)
      (firstOrderIdealIncl_comp_map i)) := by
  let qIso : Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) ≅
      Hom.idealSheaf i :=
    { hom := firstOrderQuotientInv i
      inv := cokernel.π (Modules.idealAction (Hom.idealSheafSubobject i)
        (Hom.idealSheaf i))
      hom_inv_id := firstOrderQuotient_inv_pi i
      inv_hom_id := firstOrderQuotient_pi_inv i }
  letI : IsIso qIso.hom := qIso.isIso_hom
  refine KernelFork.IsLimit.ofι (firstOrderIdealIncl i)
    (firstOrderIdealIncl_comp_map i) (fun {W} g hg ↦
      kernel.lift (Hom.idealSheafMap i) g hg ≫
        (Hom.idealSheaf_spec i).inv ≫ qIso.inv) ?_ ?_
  · intro W g hg
    rw [firstOrderIdealIncl_eq]
    change kernel.lift (Hom.idealSheafMap i) g hg ≫
      (Hom.idealSheaf_spec i).inv ≫ qIso.inv ≫ qIso.hom ≫ Hom.idealSheafι i = g
    simp only [← Category.assoc, qIso.inv_hom_id, Category.id_comp]
    change kernel.lift (Hom.idealSheafMap i) g hg ≫
      (kernelSubobjectIso (Hom.idealSheafMap i)).inv ≫
        (kernelSubobject (Hom.idealSheafMap i)).arrow = g
    rw [kernelSubobject_arrow']
    exact kernel.lift_ι _ _ _
  · intro W g hg m hm
    apply (cancel_mono qIso.hom).1
    apply (cancel_mono (Hom.idealSheaf_spec i).hom).1
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    apply (cancel_mono (kernel.ι (Hom.idealSheafMap i))).1
    have hm' : m ≫ qIso.hom ≫ (Hom.idealSheaf_spec i).hom ≫
        kernel.ι (Hom.idealSheafMap i) = g := by
      simpa [firstOrderIdealIncl_eq, qIso, Hom.idealSheaf_spec,
        Hom.idealSheafι, Category.assoc, kernelSubobject_arrow] using hm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, kernel.lift_ι]
    exact hm'

/-- The actual module inverse image carries the first-order ideal inclusion to
the kernel of the actual inverse-image structure map.  This is obtained by
mapping the explicit kernel fork above through the left-exact inverse-image
functor; no replacement or chosen comparison map is involved. -/
def firstOrderIdealInclInverseImageIsKernel {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    IsLimit (KernelFork.ofι (f :=
      ((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
        (Hom.idealSheafMap i))
      (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
        (firstOrderIdealIncl i))
      (by
        letI : ((ringedToposHom i).toTopos.moduleInverseImage
            (structureSheaf X')).Additive :=
          (ringedToposHom i).toTopos.moduleInverseImage_additive (structureSheaf X')
        rw [← Functor.map_comp, firstOrderIdealIncl_comp_map, Functor.map_zero])) := by
  let F := (ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')
  letI : F.Additive :=
    (ringedToposHom i).toTopos.moduleInverseImage_additive (structureSheaf X')
  letI : PreservesFiniteLimits F :=
    (ringedToposHom i).toTopos.moduleInverseImage_preservesFiniteLimits
      (structureSheaf X')
  change IsLimit ((KernelFork.ofι (firstOrderIdealIncl i)
    (firstOrderIdealIncl_comp_map i)).map F)
  exact KernelFork.mapIsLimit
    (KernelFork.ofι (firstOrderIdealIncl i) (firstOrderIdealIncl_comp_map i))
    (firstOrderIdealInclIsKernel i) F

/-- On every small étale chart, the module defining-ideal map is the
original direct-image structure-sheaf map, with no change of sections. -/
theorem idealSheafMap_app_structureSheafMap {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (U : (smallEtaleSite X)ᵒᵖ) (r : (structureSheaf X).obj.obj U) :
    (Hom.idealSheafMap i).val.app U r = (structureSheafMap i).hom.app U r :=
  rfl

/-- The first-order quotient inclusion is killed componentwise by the original
small-site structure map, before any inverse-image or restriction comparison. -/
theorem firstOrderIdealIncl_app_structureSheafMap {Z X : AlgebraicSpace S}
    (i : Z ⟶ X) [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (m : (Modules.quotientByIdeal (Hom.idealSheafSubobject i)
      (Hom.idealSheaf i)).val.obj U) :
    (structureSheafMap i).hom.app U ((firstOrderIdealIncl i).val.app U m) = 0 := by
  have h := congrArg (fun k ↦ k.val.app U m) (firstOrderIdealIncl_comp_map i)
  exact h

/-- Forgetting the genuine ring structure map to abelian groups annihilates
the first-order inclusion. This compares the original small-site map with the
module kernel map on every component, rather than replacing reduction by a
map out of an ambient ideal. -/
theorem firstOrderIdealIncl_comp_structureSheafMapAdd {Z X : AlgebraicSpace S}
    (i : Z ⟶ X) [IsFirstOrderThickening i] :
    (SheafOfModules.toSheaf (structureSheaf X)).map (firstOrderIdealIncl i) ≫
      (unitToForgetAddIso X).hom ≫
      (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).map
        (structureSheafMap i) = 0 := by
  ext U m
  exact firstOrderIdealIncl_app_structureSheafMap i U m

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Reconstructing the small-site ringed map recovers its specified direct presentation. -/
private theorem directStructureMap_underlying {X Y : AlgebraicSpace S} (i : X ⟶ Y) :
    (ringedToposHom i).underlyingDirectImageMap =
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (structureSheafMap i) ≫ (ringPushforwardForgetIso i).hom.app (structureSheaf X) := by
  have hu := RingedSite.ToposHom.underlyingDirectImageMap_eq_adjunct (ringedToposHom i)
  have h : (ringedToposHom i).underlyingMap =
      (((morphismOfTopoi i).adjunction.homEquiv _ _).symm
        ((sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
          (structureSheafMap i) ≫ (ringPushforwardForgetIso i).hom.app (structureSheaf X))) := by
    ext U x
    simp [RingedSite.ToposHom.underlyingMap, ringedToposHom,
      EtaleRingedTopos.ringedHom, RingedSite.ToposHom.ofDirectImage,
      RingedSite.ToposHom.Direct.inverseStructureMap, RingedSite.ToposHom.Direct.inverseMap,
      MorphismOfTopoiIn.ringInverseImageForgetIso,
      MorphismOfTopoiIn.internalRingInverseImageForgetIso,
      Functor.mapRingOfFiniteProductsForgetIso,
      Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso,
      Sheaf.InternalRing.toFromIso,
      MorphismOfTopoiIn.internalRingAdjunction, Functor.mapRingOfFiniteProductsAdjunction,
      Functor.mapRingAdjunction]
    rfl
  exact hu.trans ((congrArg ((morphismOfTopoi i).adjunction.homEquiv _ _) h).trans
    (((morphismOfTopoi i).adjunction.homEquiv _ _).apply_symm_apply _))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The unit-module comparison gives the original small-site structure map after forgetting. -/
private theorem actual_structureMap_underlying {X Y : AlgebraicSpace S} (i : X ⟶ Y) :
    (EtaleAdditive.ForgetComparison.forgetAdd Y).map (structureSheafMapAdd i) ≫
        (EtaleAdditive.directImageForgetIso i).hom.app (smallStructureAdd X) =
      (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (structureSheafMap i) ≫ (ringPushforwardForgetIso i).hom.app (structureSheaf X) := by
  simp only [structureSheafMapAdd, Functor.map_comp, Category.assoc]
  erw [(EtaleAdditive.directImageForgetIso i).hom.naturality (unitToForgetAddIso X).hom]
  change
    (𝟙 _) ≫
      ((unitUnderlyingIso Y).hom ≫ (ringedToposHom i).underlyingDirectImageMap ≫
        (typePushforward i).map (unitUnderlyingIso X).inv ≫
        (ModulePushforward.forgetIso (ringedToposHom i)).inv.app
          (SheafOfModules.unit (structureSheaf X))) ≫
      ((𝟙 _) ≫ (ModulePushforward.forgetIso (ringedToposHom i)).hom.app
          (SheafOfModules.unit (structureSheaf X)) ≫
        (typePushforward i).map (𝟙 _) ≫
        (EtaleAdditive.directImageForgetIso i).inv.app
          ((SheafOfModules.toSheaf (structureSheaf X)).obj
            (SheafOfModules.unit (structureSheaf X)))) ≫
      (EtaleAdditive.directImageForgetIso i).hom.app
        ((SheafOfModules.toSheaf (structureSheaf X)).obj
          (SheafOfModules.unit (structureSheaf X))) ≫
      (typePushforward i).map (𝟙 _) = _
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_app_assoc,
    (typePushforward i).map_id, Category.comp_id, unitUnderlyingIso, Iso.refl_hom, Iso.refl_inv]
  have h_id := (typePushforward i).map_id
    ((ToInternal.underlying (structureSheaf X)).obj
      (SheafOfModules.unit (structureSheaf X)))
  erw [h_id]
  ext U r
  exact congrArg (fun k ↦ k.hom.app U r) (directStructureMap_underlying i)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The first-order quotient inclusion is killed by the actual additive direct image. -/
theorem firstOrderIdealIncl_comp_actualStructureSheafMapAdd {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsFirstOrderThickening i] :
    (SheafOfModules.toSheaf (structureSheaf X)).map (firstOrderIdealIncl i) ≫
      (unitToForgetAddIso X).hom ≫ structureSheafMapAdd i = 0 := by
  ext U m
  have hm := firstOrderIdealIncl_app_structureSheafMap i U m
  have h := actual_structureMap_underlying i
  have hval := congrArg (fun k ↦ k.hom.app U ((firstOrderIdealIncl i).val.app U m)) h
  have hzero := congrArg (fun k ↦ k.hom.app U (0 : (structureSheaf X).obj.obj U)) h
  have hinj := ((EtaleAdditive.directImageForgetIso i).app (smallStructureAdd Z)).hom_inv_id
  have hinjU := congrArg (fun k ↦ k.hom.app U) hinj
  apply (show Function.Injective (((EtaleAdditive.directImageForgetIso i).hom.app
      (smallStructureAdd Z)).hom.app U) from
    fun a b hab ↦ by
      have ha := ConcreteCategory.congr_hom hinjU a
      have hb := ConcreteCategory.congr_hom hinjU b
      exact ha.symm.trans ((congrArg
        (((EtaleAdditive.directImageForgetIso i).inv.app (smallStructureAdd Z)).hom.app U)
          hab).trans hb))
  change _ = (((EtaleAdditive.directImageForgetIso i).hom.app
    (smallStructureAdd Z)).hom.app U)
      (0 : ((EtaleAdditive.directImage i).obj (smallStructureAdd Z)).obj.obj U)
  rw [show (0 : ((EtaleAdditive.directImage i).obj (smallStructureAdd Z)).obj.obj U) =
    (structureSheafMapAdd i).hom.app U 0 from ((structureSheafMapAdd i).hom.app U).hom.map_zero.symm]
  exact hval.trans ((congrArg (((ringPushforwardForgetIso i).hom.app (structureSheaf Z)).hom.app U)
    (hm.trans (((structureSheafMap i).hom.app U).hom.map_zero.symm))).trans hzero.symm)

/-- Naturality of the objectwise additive maps underlying a relative derivation. -/
theorem derivationAdditiveMap_naturality {Y B : AlgebraicSpace S} (sY : Y ⟶ B)
    (F : Y.Modules) (D : Hom.derivations sY F)
    {U V : (smallEtaleSite Y)ᵒᵖ} (g : U ⟶ V) :
    ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y)).obj.map g ≫ AddCommGrpCat.ofHom D.d =
      AddCommGrpCat.ofHom D.d ≫
        ((SheafOfModules.toSheaf (structureSheaf Y)).obj F).obj.map g :=
  sorry

/-- The underlying presheaf morphism of a relative derivation, assembled from `D.d`. -/
def derivationAdditiveMap_presheaf {Y B : AlgebraicSpace S} (sY : Y ⟶ B)
    (F : Y.Modules) (D : Hom.derivations sY F) :
    ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y)).obj ⟶
      ((SheafOfModules.toSheaf (structureSheaf Y)).obj F).obj :=
  { app := fun _ ↦ AddCommGrpCat.ofHom D.d
    naturality := fun _ _ g ↦ derivationAdditiveMap_naturality sY F D g }

/-- The underlying natural transformation has the sectionwise additive maps of the derivation as components. -/
theorem derivationAdditiveMap_presheaf_eq {Y B : AlgebraicSpace S} (sY : Y ⟶ B)
    (F : Y.Modules) (D : Hom.derivations sY F) :
    derivationAdditiveMap_presheaf sY F D =
      { app := fun _ ↦ AddCommGrpCat.ofHom D.d
        naturality := fun _ _ g ↦ derivationAdditiveMap_naturality sY F D g } :=
  rfl

/-- The additive sheaf morphism `𝒪_Y ⟶ F` induced by the objectwise maps `D.d`. -/
def derivationAdditiveMap {Y B : AlgebraicSpace S} (sY : Y ⟶ B) (F : Y.Modules)
    (D : Hom.derivations sY F) :
    (sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf Y) ⟶
      (SheafOfModules.toSheaf (structureSheaf Y)).obj F :=
  InducedCategory.homMk (derivationAdditiveMap_presheaf sY F D)

/-- The additive sheaf map is induced by the sectionwise maps of the derivation. -/
theorem derivationAdditiveMap_eq {Y B : AlgebraicSpace S} (sY : Y ⟶ B)
    (F : Y.Modules) (D : Hom.derivations sY F) :
    derivationAdditiveMap sY F D =
      InducedCategory.homMk (derivationAdditiveMap_presheaf sY F D) :=
  rfl

/-- Inverse image of `iY^♯ : 𝒪_{Y'} ⟶ 𝒪_Y` along `a`, on `X_spaces,étale`. -/
def inverseImageRestriction {X Y Y' : AlgebraicSpace S} (a : X ⟶ Y) (iY : Y ⟶ Y') :
    inverseImageClosedStructureSheaf a iY ⟶
      (spacesRingedToposHom a).toTopos.ringInverseImage.obj (spacesStructureSheaf Y) :=
  (spacesRingedToposHom a).toTopos.ringInverseImage.map
    (closedStructureSheaf_structureMap iY)

/-- The pulled restriction is the ring inverse image of the closed structure-sheaf map. -/
theorem inverseImageRestriction_eq {X Y Y' : AlgebraicSpace S} (a : X ⟶ Y)
    (iY : Y ⟶ Y') :
    inverseImageRestriction a iY =
      (spacesRingedToposHom a).toTopos.ringInverseImage.map
        (closedStructureSheaf_structureMap iY) :=
  rfl

/-- Restriction `𝒪_{Y'} ⟶ 𝒪_Y` pulled to `X_étale`. -/
def pulledRestriction {X Y Y' : AlgebraicSpace S} (a : X ⟶ Y) (iY : Y ⟶ Y') :
    (EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY)) ⟶
      (EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj
          ((spacesRingedToposHom a).toTopos.ringInverseImage.obj
            (spacesStructureSheaf Y))) :=
  (EtaleAdditive.restriction X).map ((forgetSpacesRing X).map (inverseImageRestriction a iY))

/-- The small étale restriction map is the restriction of the additive inverse-image map. -/
theorem pulledRestriction_eq {X Y Y' : AlgebraicSpace S} (a : X ⟶ Y) (iY : Y ⟶ Y') :
    pulledRestriction a iY =
      (EtaleAdditive.restriction X).map
        ((forgetSpacesRing X).map (inverseImageRestriction a iY)) :=
  rfl

/-- Inverse image of the additive sheaf map induced by `D.d`. -/
def pulledDerivation {X Y B : AlgebraicSpace S} (sY : Y ⟶ B) (a : X ⟶ Y)
    {F : X.Modules} (D : Hom.derivations sY ((Modules.pushforward a).obj F)) :
    (EtaleAdditive.inverseImage a).obj
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) ⟶
      (EtaleAdditive.inverseImage a).obj
        ((SheafOfModules.toSheaf (structureSheaf Y)).obj
          ((Modules.pushforward a).obj F)) :=
  (EtaleAdditive.inverseImage a).map
    (derivationAdditiveMap sY ((Modules.pushforward a).obj F) D)

/-- The pulled derivation is the additive inverse image of its underlying sheaf map. -/
theorem pulledDerivation_eq {X Y B : AlgebraicSpace S} (sY : Y ⟶ B) (a : X ⟶ Y)
    {F : X.Modules} (D : Hom.derivations sY ((Modules.pushforward a).obj F)) :
    pulledDerivation sY a D =
      (EtaleAdditive.inverseImage a).map
        (derivationAdditiveMap sY ((Modules.pushforward a).obj F) D) :=
  rfl

/-- The adjunct of `D.d`, as an abelian sheaf map `a⁻¹ 𝒪_Y ⟶ C` on `X_étale`. -/
def derivationAdjunct {X Y B : AlgebraicSpace S} (sY : Y ⟶ B) (a : X ⟶ Y)
    {F : X.Modules} (D : Hom.derivations sY ((Modules.pushforward a).obj F)) :
    (EtaleAdditive.inverseImage a).obj
        ((sheafCompose (smallEtaleTopology Y) (forget₂ RingCat AddCommGrpCat.{u})).obj
          (structureSheaf Y)) ⟶
      (SheafOfModules.toSheaf (structureSheaf X)).obj F :=
  pulledDerivation sY a D ≫
    (EtaleAdditive.inverseImage a).map (modulePushforwardForgetAdd a F) ≫
    (EtaleAdditive.adjunction a).counit.app
      ((SheafOfModules.toSheaf (structureSheaf X)).obj F)

/-- The adjunct of a derivation is its inverse image followed by the direct-image comparison and counit. -/
theorem derivationAdjunct_eq {X Y B : AlgebraicSpace S} (sY : Y ⟶ B) (a : X ⟶ Y)
    {F : X.Modules} (D : Hom.derivations sY ((Modules.pushforward a).obj F)) :
    derivationAdjunct sY a D =
      pulledDerivation sY a D ≫
        (EtaleAdditive.inverseImage a).map (modulePushforwardForgetAdd a F) ≫
        (EtaleAdditive.adjunction a).counit.app
          ((SheafOfModules.toSheaf (structureSheaf X)).obj F) :=
  rfl

/-- Identify the pushed-forward conormal with its supported quotient using the actual
coborder and module-unit inverse section maps. -/
def pushforwardConormalToQuotient {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    (Modules.pushforward i).obj (Hom.conormalSheaf i) ⟶
      Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) :=
  (Modules.pushforward i).map (pullbackQuotientToConormalInv i) ≫
    conormalQuotientUnitInv i

set_option backward.isDefEq.respectTransparency false in
/-- The supported quotient comparison recovers the canonical quotient-to-conormal map. -/
@[simp]
theorem unit_map_comp_pushforwardConormalToQuotient {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    (Modules.pullbackPushforwardAdjunction i).unit.app
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
      (Modules.pushforward i).map (pullbackQuotientToConormal i) ≫
      pushforwardConormalToQuotient i = 𝟙 _ := by
  have h : pullbackQuotientToConormal i ≫ pullbackQuotientToConormalInv i = 𝟙 _ :=
    (pullbackQuotientToConormalIso i).hom_inv_id
  simp only [pushforwardConormalToQuotient, ← Category.assoc]
  rw [Category.assoc _ ((Modules.pushforward i).map (pullbackQuotientToConormal i)),
    ← Functor.map_comp, h, CategoryTheory.Functor.map_id, Category.comp_id]
  exact conormalQuotientUnit_hom_inv_id i

set_option backward.isDefEq.respectTransparency false in
/-- The canonical quotient-to-conormal map recovers every pushed-forward conormal section. -/
@[simp]
theorem pushforwardConormalToQuotient_comp_unit_map {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    pushforwardConormalToQuotient i ≫
      (Modules.pullbackPushforwardAdjunction i).unit.app
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
      (Modules.pushforward i).map (pullbackQuotientToConormal i) = 𝟙 _ := by
  have h : pullbackQuotientToConormalInv i ≫ pullbackQuotientToConormal i = 𝟙 _ :=
    (pullbackQuotientToConormalIso i).inv_hom_id
  simp only [pushforwardConormalToQuotient, Category.assoc]
  rw [← Category.assoc (conormalQuotientUnitInv i), conormalQuotientUnit_inv_hom_id,
    Category.id_comp, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- The additive map `i_* C_{X/X'} ⟶ 𝒪_{X'}` obtained from `I/I² ⟶ 𝒪` after
identifying `i_* C` with `I/I²`. -/
def pushforwardConormalToStructure {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    (EtaleAdditive.directImage i).obj
        ((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i)) ⟶
      (sheafCompose (smallEtaleTopology X') (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X') :=
  modulePushforwardForgetAddInv i (Hom.conormalSheaf i) ≫
    (SheafOfModules.toSheaf (structureSheaf X')).map (pushforwardConormalToQuotient i) ≫
    (SheafOfModules.toSheaf (structureSheaf X')).map (firstOrderIdealIncl i) ≫
    (unitToForgetAddIso X').hom

/-- The supported conormal inclusion is the quotient comparison followed by the first-order ideal inclusion. -/
theorem pushforwardConormalToStructure_eq {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    pushforwardConormalToStructure i =
      modulePushforwardForgetAddInv i (Hom.conormalSheaf i) ≫
        (SheafOfModules.toSheaf (structureSheaf X')).map (pushforwardConormalToQuotient i) ≫
        (SheafOfModules.toSheaf (structureSheaf X')).map (firstOrderIdealIncl i) ≫
        (unitToForgetAddIso X').hom :=
  rfl

/-- The supported conormal inclusion is killed by the additive form of the
original small-site ring structure map. The target here is the additive sheaf
of the ring direct image; transporting it to additive direct image is a
separate comparison. -/
theorem pushforwardConormalToStructure_comp_structureSheafMapAdd
    {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsFirstOrderThickening i] :
    pushforwardConormalToStructure i ≫
      (sheafCompose (smallEtaleTopology X') (forget₂ RingCat AddCommGrpCat.{u})).map
        (structureSheafMap i) = 0 := by
  simp only [pushforwardConormalToStructure, Category.assoc,
    firstOrderIdealIncl_comp_structureSheafMapAdd, comp_zero]

/-- The actual additive direct-image structure map kills the supported conormal. -/
theorem pushforwardConormalToStructure_comp_actualStructureSheafMapAdd
    {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsFirstOrderThickening i] :
    pushforwardConormalToStructure i ≫ structureSheafMapAdd i = 0 := by
  simp only [pushforwardConormalToStructure, Category.assoc,
    firstOrderIdealIncl_comp_actualStructureSheafMapAdd, comp_zero]

/-- The comparison `F ⟶ i^{-1} i_* F` on a first-order thickening. -/
def toInverseImagePushforward {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    F ⟶ (EtaleAdditive.inverseImage i).obj ((EtaleAdditive.directImage i).obj F) :=
  (EtaleAdditive.Thickening.counitIso i F).inv

/-- The map into inverse image of direct image is the explicit inverse of the thickening counit. -/
theorem toInverseImagePushforward_eq {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    toInverseImagePushforward i F =
      (EtaleAdditive.Thickening.counitIso i F).inv :=
  rfl

/-- The original counit followed by the comparison is the identity. -/
theorem counit_toInverseImagePushforward {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    (EtaleAdditive.adjunction i).counit.app F ≫ toInverseImagePushforward i F = 𝟙 _ :=
  (EtaleAdditive.Thickening.counitIso i F).hom_inv_id

/-- The comparison followed by the original counit is the identity. -/
theorem toInverseImagePushforward_counit {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    toInverseImagePushforward i F ≫ (EtaleAdditive.adjunction i).counit.app F = 𝟙 F :=
  (EtaleAdditive.Thickening.counitIso i F).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The inverse thickening counit is natural for the specified additive direct image. -/
theorem toInverseImagePushforward_naturality {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i]
    {F G : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) :
    φ ≫ toInverseImagePushforward i G =
      toInverseImagePushforward i F ≫
        (EtaleAdditive.inverseImage i).map ((EtaleAdditive.directImage i).map φ) := by
  have h := (EtaleAdditive.adjunction i).counit.naturality φ
  change (EtaleAdditive.inverseImage i).map ((EtaleAdditive.directImage i).map φ) ≫
    (EtaleAdditive.adjunction i).counit.app G =
      (EtaleAdditive.adjunction i).counit.app F ≫ φ at h
  calc
    _ = toInverseImagePushforward i F ≫
        ((EtaleAdditive.adjunction i).counit.app F ≫ φ) ≫
          toInverseImagePushforward i G := by
      simp only [← Category.assoc, toInverseImagePushforward_counit, Category.id_comp]
    _ = _ := by
      rw [← h]
      simp only [Category.assoc, counit_toInverseImagePushforward]
      erw [Category.comp_id]

/-- The specified identity comparisons assemble naturally over the actual module category. -/
def toSheafUnderlyingNatIso (X : AlgebraicSpace S) :
    SheafOfModules.toSheaf (structureSheaf X) ⋙
        EtaleAdditive.ForgetComparison.forgetAdd X ≅
      ToInternal.underlying (structureSheaf X) :=
  NatIso.ofComponents (toSheafUnderlyingIso X) (by
    intro F G φ
    ext U m
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The original two additive direct-image comparisons are inverse. -/
theorem modulePushforwardForgetAdd_hom_inv_id {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) (F : X.Modules) :
    modulePushforwardForgetAdd i F ≫ modulePushforwardForgetAddInv i F = 𝟙 _ := by
  apply (EtaleAdditive.ForgetComparison.forgetAdd Y).map_injective
  change
    ((toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom i)).hom.app F ≫
      (typePushforward i).map (toSheafUnderlyingIso X F).inv ≫
      (EtaleAdditive.directImageForgetIso i).inv.app _) ≫
    ((EtaleAdditive.directImageForgetIso i).hom.app _ ≫
      (typePushforward i).map (toSheafUnderlyingIso X F).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom i)).inv.app F ≫
      (toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse specified additive comparison also recovers the original direct image. -/
theorem modulePushforwardForgetAdd_inv_hom_id {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) (F : X.Modules) :
    modulePushforwardForgetAddInv i F ≫ modulePushforwardForgetAdd i F = 𝟙 _ := by
  apply (EtaleAdditive.ForgetComparison.forgetAdd Y).map_injective
  change
    ((EtaleAdditive.directImageForgetIso i).hom.app _ ≫
      (typePushforward i).map (toSheafUnderlyingIso X F).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom i)).inv.app F ≫
      (toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).inv) ≫
    ((toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).hom ≫
      (ModulePushforward.forgetIso (ringedToposHom i)).hom.app F ≫
      (typePushforward i).map (toSheafUnderlyingIso X F).inv ≫
      (EtaleAdditive.directImageForgetIso i).inv.app _) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]

/-- The original direct-image comparisons, bundled with their proved inverse laws. -/
def modulePushforwardForgetAddIso {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) (F : X.Modules) :
    (SheafOfModules.toSheaf (structureSheaf Y)).obj ((Modules.pushforward i).obj F) ≅
      (EtaleAdditive.directImage i).obj
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F) where
  hom := modulePushforwardForgetAdd i F
  inv := modulePushforwardForgetAddInv i F
  hom_inv_id := modulePushforwardForgetAdd_hom_inv_id i F
  inv_hom_id := modulePushforwardForgetAdd_inv_hom_id i F

set_option backward.isDefEq.respectTransparency false in
/-- The original additive inverse-image mate intertwines the original geometric counits. -/
theorem inverseImageForgetAddHom_counit {X Y : AlgebraicSpace S} (i : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    inverseImageForgetAddHom i ((EtaleAdditive.directImage i).obj F) ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.adjunction i).counit.app F) =
      ((morphismOfTopoi i).adjunction.homEquiv _ _).symm
        ((EtaleAdditive.directImageForgetIso i).hom.app F) := by
  apply ((morphismOfTopoi i).adjunction.homEquiv _ _).injective
  simp only [inverseImageForgetAddHom, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  have hn := (EtaleAdditive.directImageForgetIso i).hom.naturality
    ((EtaleAdditive.adjunction i).counit.app F)
  change
    (EtaleAdditive.ForgetComparison.forgetAdd Y).map
      ((EtaleAdditive.directImage i).map ((EtaleAdditive.adjunction i).counit.app F)) ≫
      (EtaleAdditive.directImageForgetIso i).hom.app F =
    (EtaleAdditive.directImageForgetIso i).hom.app _ ≫
      (morphismOfTopoi i).pushforward.map
        ((EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.adjunction i).counit.app F)) at hn
  calc
    _ = (EtaleAdditive.ForgetComparison.forgetAdd Y).map
        ((EtaleAdditive.adjunction i).unit.app ((EtaleAdditive.directImage i).obj F) ≫
          (EtaleAdditive.directImage i).map ((EtaleAdditive.adjunction i).counit.app F)) ≫
        (EtaleAdditive.directImageForgetIso i).hom.app F := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      exact congrArg
        ((EtaleAdditive.ForgetComparison.forgetAdd Y).map
          ((EtaleAdditive.adjunction i).unit.app ((EtaleAdditive.directImage i).obj F)) ≫ ·)
        hn.symm
    _ = _ := by
      rw [Adjunction.right_triangle_components]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Equiv.apply_symm_apply _ _).symm

/-- Compare the actual module inverse image with the actual additive inverse image
on underlying sheaves. Every factor is an existing specified comparison. -/
def moduleInverseImageAdditiveUnderlyingIso {X Y : AlgebraicSpace S} (i : X ⟶ Y) :
    (ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y) ⋙
        ToInternal.underlying
          ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y)) ≅
      (SheafOfModules.toSheaf (structureSheaf Y) ⋙ EtaleAdditive.inverseImage i) ⋙
        EtaleAdditive.ForgetComparison.forgetAdd X :=
  (ringedToposHom i).toTopos.moduleInverseImageForgetIso (structureSheaf Y) ≪≫
    Functor.isoWhiskerRight (toSheafUnderlyingNatIso Y).symm
      (ringedToposHom i).toTopos.inverseImage ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf (structureSheaf Y))
      (EtaleAdditive.ForgetComparison.underlyingIso i) ≪≫
    (Functor.associator _ _ _).symm

/-- The geometric module counit before extending scalars. Its source and target
retain the actual inverse-image ring and the actual structure-map restriction. -/
def moduleInverseImageCounit {X Y : AlgebraicSpace S} (i : X ⟶ Y) (F : X.Modules) :
    ((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y)).obj
        ((Modules.pushforward i).obj F) ⟶
      (SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F :=
  (ringedToposHom i).toTopos.moduleUnmate (structureSheaf Y) _ _
    ((ringedToposHom i).moduleRightComparisonInv F)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the geometric module counit gives its specified topos transpose. -/
theorem moduleInverseImageCounit_underlying {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) (F : X.Modules) :
    (ToInternal.underlying
      ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y))).map
        (moduleInverseImageCounit i F) =
      ((ringedToposHom i).toTopos.moduleInverseImageForgetIso (structureSheaf Y)).hom.app
          ((Modules.pushforward i).obj F) ≫
        ((ringedToposHom i).toTopos.adjunction.homEquiv _ _).symm
          ((ModulePushforward.forgetIso (ringedToposHom i)).hom.app F) := by
  change
    ((ringedToposHom i).toTopos.moduleInverseImageForgetIso (structureSheaf Y)).hom.app
        ((Modules.pushforward i).obj F) ≫
      ((ringedToposHom i).toTopos.adjunction.homEquiv _ _).symm
        (((ModulePushforward.forgetIso (ringedToposHom i)).hom.app F ≫
          (ringedToposHom i).moduleRightCompositeForgetIso.inv.app F) ≫
          ((ringedToposHom i).toTopos.moduleRightOverForgetIso
            (structureSheaf Y)).hom.app
              ((SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F)) = _
  change _ ≫ ((ringedToposHom i).toTopos.adjunction.homEquiv _ _).symm
    (((ModulePushforward.forgetIso (ringedToposHom i)).hom.app F ≫
      (ringedToposHom i).moduleRightCompositeForgetIso.inv.app F) ≫
        (ringedToposHom i).moduleRightCompositeForgetIso.hom.app F) = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Compose a natural comparison with its counit mate before specializing to
module carriers. This keeps the calculation independent of ring presentations. -/
private theorem counit_comparison_transport
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {A₀ A₁ A₂ : C} {B₀ B₁ N₁ N₂ : D}
    (u : A₀ ⟶ A₁) (v : A₁ ⟶ A₂) (d : A₂ ⟶ R.obj B₀)
    (c₁ : L.obj A₁ ⟶ N₁) (c₂ : L.obj A₂ ⟶ N₂)
    (δ : N₁ ⟶ N₂) (ε : N₂ ⟶ B₀) (w : B₀ ⟶ B₁)
    (hn : L.map v ≫ c₂ = c₁ ≫ δ)
    (hc : c₂ ≫ ε = (adj.homEquiv _ _).symm d) :
    L.map u ≫ c₁ ≫ δ ≫ ε ≫ w =
      (adj.homEquiv _ _).symm (u ≫ v ≫ d ≫ R.map w) := by
  rw [← reassoc_of% hn, reassoc_of% hc,
    ← adj.homEquiv_naturality_right_symm,
    ← adj.homEquiv_naturality_left_symm,
    ← adj.homEquiv_naturality_left_symm]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The module counit is the original additive counit under the fixed forgetful
comparisons. This relates the actual module action to the geometric counit. -/
theorem moduleInverseImageCounit_additive {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) (F : X.Modules) :
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app ((Modules.pushforward i).obj F) ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.inverseImage i).map (modulePushforwardForgetAdd i F) ≫
            (EtaleAdditive.adjunction i).counit.app
              ((SheafOfModules.toSheaf (structureSheaf X)).obj F)) ≫
        (toSheafUnderlyingIso X F).hom =
      (ToInternal.underlying
        ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y))).map
          (moduleInverseImageCounit i F) := by
  let A := (SheafOfModules.toSheaf (structureSheaf Y)).obj ((Modules.pushforward i).obj F)
  let B := (SheafOfModules.toSheaf (structureSheaf X)).obj F
  have hc :
      (EtaleAdditive.ForgetComparison.underlyingIso i).hom.app
          ((EtaleAdditive.directImage i).obj B) ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((EtaleAdditive.adjunction i).counit.app B) =
      ((morphismOfTopoi i).adjunction.homEquiv _ _).symm
        ((EtaleAdditive.directImageForgetIso i).hom.app B) := by
    rw [EtaleAdditive.ForgetComparison.underlyingIso_hom_mate]
    exact inverseImageForgetAddHom_counit i B
  have hp :
      (toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).inv ≫
        (EtaleAdditive.ForgetComparison.forgetAdd Y).map
          (modulePushforwardForgetAdd i F) ≫
        (EtaleAdditive.directImageForgetIso i).hom.app B ≫
        (morphismOfTopoi i).pushforward.map (toSheafUnderlyingIso X F).hom =
      (ModulePushforward.forgetIso (ringedToposHom i)).hom.app F := by
    change _ ≫
      ((toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).hom ≫
        (ModulePushforward.forgetIso (ringedToposHom i)).hom.app F ≫
        (morphismOfTopoi i).pushforward.map (toSheafUnderlyingIso X F).inv ≫
        (EtaleAdditive.directImageForgetIso i).inv.app B) ≫ _ ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc]
    erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hn := (EtaleAdditive.ForgetComparison.underlyingIso i).hom.naturality
    (modulePushforwardForgetAdd i F)
  change
    (morphismOfTopoi i).inverseImage.map
        ((EtaleAdditive.ForgetComparison.forgetAdd Y).map (modulePushforwardForgetAdd i F)) ≫
      (EtaleAdditive.ForgetComparison.underlyingIso i).hom.app
        ((EtaleAdditive.directImage i).obj B) =
    (EtaleAdditive.ForgetComparison.underlyingIso i).hom.app A ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map (modulePushforwardForgetAdd i F)) at hn
  have h := counit_comparison_transport (morphismOfTopoi i).adjunction
    (toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).inv
    ((EtaleAdditive.ForgetComparison.forgetAdd Y).map (modulePushforwardForgetAdd i F))
    ((EtaleAdditive.directImageForgetIso i).hom.app B)
    ((EtaleAdditive.ForgetComparison.underlyingIso i).hom.app A)
    ((EtaleAdditive.ForgetComparison.underlyingIso i).hom.app
      ((EtaleAdditive.directImage i).obj B))
    ((EtaleAdditive.ForgetComparison.forgetAdd X).map
      ((EtaleAdditive.inverseImage i).map (modulePushforwardForgetAdd i F)))
    ((EtaleAdditive.ForgetComparison.forgetAdd X).map
      ((EtaleAdditive.adjunction i).counit.app B))
    (toSheafUnderlyingIso X F).hom hn hc
  have hs := h.trans
    (congrArg (((morphismOfTopoi i).adjunction.homEquiv _ _).symm) hp)
  have hf := congrArg
    ((((ringedToposHom i).toTopos.moduleInverseImageForgetIso (structureSheaf Y)).hom.app
      ((Modules.pushforward i).obj F)) ≫ ·) hs
  have ht := hf.trans (moduleInverseImageCounit_underlying i F).symm
  change
    (((ringedToposHom i).toTopos.moduleInverseImageForgetIso (structureSheaf Y)).hom.app
        ((Modules.pushforward i).obj F) ≫
      (morphismOfTopoi i).inverseImage.map
        (toSheafUnderlyingIso Y ((Modules.pushforward i).obj F)).inv ≫
      (EtaleAdditive.ForgetComparison.underlyingIso i).hom.app A) ≫ _ ≫ _ = _
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using ht

/-- The inverse module counit along a thickening, with both functions
specified by the original additive counit and the module/additive comparisons.
This does not select an inverse from an invertibility assertion. -/
def moduleInverseImageCounitUnderlyingIso {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (F : X.Modules) :
    (ToInternal.underlying
        ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y))).obj
      (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y)).obj
        ((Modules.pushforward i).obj F)) ≅
      (ToInternal.underlying
        ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y))).obj
        ((SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F) :=
  (moduleInverseImageAdditiveUnderlyingIso i).app ((Modules.pushforward i).obj F) ≪≫
    (EtaleAdditive.ForgetComparison.forgetAdd X).mapIso
      ((EtaleAdditive.inverseImage i).mapIso (modulePushforwardForgetAddIso i F) ≪≫
        EtaleAdditive.Thickening.counitIso i
          ((SheafOfModules.toSheaf (structureSheaf X)).obj F)) ≪≫
    toSheafUnderlyingIso X F

/-- The explicit underlying isomorphism has the actual linear module counit as hom. -/
theorem moduleInverseImageCounitUnderlyingIso_hom {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (F : X.Modules) :
    (moduleInverseImageCounitUnderlyingIso i F).hom =
      (ToInternal.underlying
        ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y))).map
          (moduleInverseImageCounit i F) :=
  moduleInverseImageCounit_additive i F

set_option backward.isDefEq.respectTransparency false in
/-- The original inverse additive counit and direct-image comparison preserve
the inverse-image scalar action. Scalars act on the target through the fixed
ringed-topos structure map. -/
theorem moduleInverseImageCounitUnderlyingIso_inv_smul {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (F : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ)
    (r : ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y)).obj.obj U)
    (m : ((SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F).val.obj U) :
    (moduleInverseImageCounitUnderlyingIso i F).inv.hom.app U (r • m) =
      @SMul.smul
        (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y)).obj.obj U)
        ((((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y)).obj
          ((Modules.pushforward i).obj F)).val.obj U) inferInstance r
        ((moduleInverseImageCounitUnderlyingIso i F).inv.hom.app U m) := by
  let e := moduleInverseImageCounitUnderlyingIso i F
  have hinv (x : ((SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F).val.obj U) :
      e.hom.hom.app U (e.inv.hom.app U x) = x :=
    congrArg (fun k ↦ k.hom.app U x) e.inv_hom_id
  have he (x : (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y)).obj
      ((Modules.pushforward i).obj F)).val.obj U) :
      e.hom.hom.app U x = (moduleInverseImageCounit i F).val.app U x := by
    exact congrArg (fun k ↦ k.hom.app U x) (moduleInverseImageCounitUnderlyingIso_hom i F)
  apply (((sheafToPresheaf (smallEtaleTopology X) (Type u)).mapIso e).app U).toEquiv.injective
  change e.hom.hom.app U (e.inv.hom.app U (r • m)) =
    e.hom.hom.app U
      (@SMul.smul
        (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf Y)).obj.obj U)
        ((((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf Y)).obj
          ((Modules.pushforward i).obj F)).val.obj U) inferInstance r
        (e.inv.hom.app U m))
  rw [hinv, he]
  have hm : (moduleInverseImageCounit i F).val.app U (e.inv.hom.app U m) = m :=
    (he _).symm.trans (hinv m)
  calc
    _ = r • (moduleInverseImageCounit i F).val.app U (e.inv.hom.app U m) :=
      congrArg
        (fun z : ((SheafOfModules.restrictScalars (ringedToposHom i).structureMap).obj F).val.obj U ↦
          r • z) hm.symm
    _ = _ := (((moduleInverseImageCounit i F).val.app U).hom.map_smul r _).symm

/-- The fixed comparison into the inverse image of the ambient ideal quotient.
All factors are the original counit inverse and supported quotient comparison. -/
def conormalToInverseImageQuotient {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    (SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i) ⟶
      (EtaleAdditive.inverseImage i).obj
        ((SheafOfModules.toSheaf (structureSheaf X')).obj
          (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) :=
  toInverseImagePushforward i
      ((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i)) ≫
    (EtaleAdditive.inverseImage i).map
      (modulePushforwardForgetAddInv i (Hom.conormalSheaf i) ≫
        (SheafOfModules.toSheaf (structureSheaf X')).map
          (pushforwardConormalToQuotient i))

/-- The original conormal-to-quotient comparison, expressed in the actual module
inverse image using the specified additive/module forgetful isomorphism. -/
def conormalToInverseImageModule {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    (ToInternal.underlying (structureSheaf X)).obj (Hom.conormalSheaf i) ⟶
      (ToInternal.underlying
          ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).obj
        (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
          (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) :=
  (toSheafUnderlyingIso X (Hom.conormalSheaf i)).inv ≫
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (conormalToInverseImageQuotient i) ≫
    (moduleInverseImageAdditiveUnderlyingIso i).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse additive counit is the inverse of the linear geometric
module counit, followed by inverse image of the specified supported quotient map. -/
theorem conormalToInverseImageModule_eq {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    conormalToInverseImageModule i =
      (moduleInverseImageCounitUnderlyingIso i (Hom.conormalSheaf i)).inv ≫
        (ToInternal.underlying
          ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
          (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
            (pushforwardConormalToQuotient i)) := by
  simp only [conormalToInverseImageModule, conormalToInverseImageQuotient,
    moduleInverseImageCounitUnderlyingIso, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc]
  change
    _ ≫ (EtaleAdditive.ForgetComparison.forgetAdd X).map
        (toInverseImagePushforward i
          ((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i))) ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map
          (modulePushforwardForgetAddInv i (Hom.conormalSheaf i))) ≫
      ((SheafOfModules.toSheaf (structureSheaf X') ⋙ EtaleAdditive.inverseImage i) ⋙
        EtaleAdditive.ForgetComparison.forgetAdd X).map
          (pushforwardConormalToQuotient i) ≫
      (moduleInverseImageAdditiveUnderlyingIso i).inv.app _ = _
  rw [(moduleInverseImageAdditiveUnderlyingIso i).inv.naturality]
  rfl


set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- Applying the scalar-extension unit, the supported quotient-to-conormal map,
then the actual conormal-to-inverse-image comparison recovers the input inverse-image
quotient section. This is the generator cancellation interface used by cartesian
base-ideal calculations. -/
theorem conormalToInverseImageModule_pullbackQuotientToConormal_unit
    {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (x : (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U) :
    (conormalToInverseImageModule i).hom.app U
        ((pullbackQuotientToConormal i).val.app U
          (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom i).structureMap).unit.app
              (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
                (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)))).val.app U x)) = x := by
  let f := ringedToposHom i
  let Q := Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)
  let C := Hom.conormalSheaf i
  let G := f.toTopos.moduleInverseImage (structureSheaf X')
  let R := SheafOfModules.restrictScalars f.structureMap
  let p := pullbackQuotientToConormal i
  let e : Q ≅ (Modules.pushforward i).obj C :=
    { hom := (Modules.pullbackPushforwardAdjunction i).unit.app Q ≫
        (Modules.pushforward i).map p
      inv := pushforwardConormalToQuotient i
      hom_inv_id := by
        simpa only [Q, p, CategoryTheory.Functor.id_obj, Category.assoc] using
          unit_map_comp_pushforwardConormalToQuotient i
      inv_hom_id := pushforwardConormalToQuotient_comp_unit_map i }
  let t := (RingedSite.ToposHom.ModulePullback.scalarAdjunction f).homEquiv
    (G.obj Q) C p
  have ht : t = G.map e.hom ≫ moduleInverseImageCounit i C := by
    have h := (Modules.pullbackPushforwardAdjunction i).homEquiv_apply Q C p
    change (Modules.pullbackPushforwardAdjunction i).homEquiv Q C p = e.hom at h
    simp only [Modules.pullbackPushforwardAdjunction,
      Adjunction.homEquiv_ofNatIsoLeft_apply, Modules.pullbackIsoTopos,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp,
      RingedSite.ToposHom.moduleAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
      RingedSite.ToposHom.moduleCompositeAdjunction, Adjunction.comp_homEquiv,
      Equiv.trans_apply] at h
    change (f.toTopos.moduleAdjunction (structureSheaf X')).homEquiv Q (R.obj C) t ≫
      f.moduleRightComparison.hom.app C = e.hom at h
    have hh := congrArg (· ≫ f.moduleRightComparison.inv.app C) h
    simp only [Category.assoc, Iso.hom_inv_id_app] at hh
    erw [Category.comp_id] at hh
    have hm : ((f.toTopos.moduleAdjunction (structureSheaf X')).homEquiv
        ((Modules.pushforward i).obj C) (R.obj C)).symm
        (f.moduleRightComparison.inv.app C) = moduleInverseImageCounit i C := by
      dsimp only [MorphismOfTopoiIn.moduleAdjunction]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    calc
      t = ((f.toTopos.moduleAdjunction (structureSheaf X')).homEquiv Q (R.obj C)).symm
          (e.hom ≫ f.moduleRightComparison.inv.app C) := by
        exact (((f.toTopos.moduleAdjunction (structureSheaf X')).homEquiv Q
          (R.obj C)).symm_apply_apply t).symm.trans
            (congrArg (((f.toTopos.moduleAdjunction (structureSheaf X')).homEquiv Q
              (R.obj C)).symm) hh)
      _ = G.map e.hom ≫ moduleInverseImageCounit i C := by
        rw [Adjunction.homEquiv_naturality_left_symm, hm]
  let F := ToInternal.underlying (f.toTopos.ringInverseImage.obj (structureSheaf X'))
  have hc : F.map t ≫ (moduleInverseImageCounitUnderlyingIso i C).inv ≫
      F.map (G.map e.inv) = 𝟙 _ := by
    rw [ht, CategoryTheory.Functor.map_comp,
      ← moduleInverseImageCounitUnderlyingIso_hom i C]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      ← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [conormalToInverseImageModule_eq]
  change (F.map t ≫ (moduleInverseImageCounitUnderlyingIso i C).inv ≫
    F.map (G.map e.inv)).hom.app U x = x
  exact congrArg (fun k ↦ k.hom.app U x) hc

set_option backward.isDefEq.respectTransparency false in
/-- Scalar compatibility of the original conormal-to-quotient comparison under
the fixed module/additive comparison. The action on the actual conormal is
reduction by the small ringed-topos structure map. -/
theorem conormalToInverseImageModule_smul {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (r : ((ringedToposHom i).toTopos.ringInverseImage.obj
      (structureSheaf X')).obj.obj U) (m : (Hom.conormalSheaf i).val.obj U) :
    (conormalToInverseImageModule i).hom.app U
        (((ringedToposHom i).structureMap.hom.app U r) • m) =
      @SMul.smul
        (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')).obj.obj U)
        ((((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
          (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U)
        inferInstance r ((conormalToInverseImageModule i).hom.app U m) := by
  have h := moduleInverseImageCounitUnderlyingIso_inv_smul i (Hom.conormalSheaf i) U r m
  change (moduleInverseImageCounitUnderlyingIso i (Hom.conormalSheaf i)).inv.hom.app U
      (((ringedToposHom i).structureMap.hom.app U r) • m) =
    @SMul.smul
      (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')).obj.obj U)
      ((((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
        ((Modules.pushforward i).obj (Hom.conormalSheaf i))).val.obj U)
      inferInstance r
      ((moduleInverseImageCounitUnderlyingIso i (Hom.conormalSheaf i)).inv.hom.app U m) at h
  rw [conormalToInverseImageModule_eq]
  change
    (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
      (pushforwardConormalToQuotient i)).val.app U
        ((moduleInverseImageCounitUnderlyingIso i (Hom.conormalSheaf i)).inv.hom.app U
          (((ringedToposHom i).structureMap.hom.app U r) • m)) = _
  rw [h]
  exact ((((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
    (pushforwardConormalToQuotient i)).val.app U).hom.map_smul r _

/-- Inverse image of the actual ambient inclusion is linear over the actual
inverse-image ring, before passing to the small-versus-spaces comparison. -/
theorem firstOrderIdealIncl_inverseImage_smul {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (r : ((ringedToposHom i).toTopos.ringInverseImage.obj
      (structureSheaf X')).obj.obj U)
    (m : (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U) :
    (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
      (firstOrderIdealIncl i)).val.app U (r • m) =
        r • (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
          (firstOrderIdealIncl i)).val.app U m := by
  exact map_smul _ r m

/-- The fixed ring comparison underlying the small-versus-spaces comparison on the
structure sheaf.  This is the same composite as `restrictInverseImageTypeHom`,
followed by the specified additive mate and the canonical ring inverse-image
forgetful comparison.  It is exposed here so that scalar calculations can be
stated against the actual ring-valued inverse image rather than an arbitrary
equivalent carrier. -/
def closedStructureSheafRingComparison {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (EtaleAdditive.ForgetComparison.forgetAdd X).obj
        ((EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj (closedStructureSheaf i))) ⟶
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj
        ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')) :=
  restrictInverseImageTypeHom i ≫
    inverseImageForgetAddInv i
      ((sheafCompose (smallEtaleTopology X') (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X')) ≫
    (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app (structureSheaf X')

theorem closedStructureSheafRingComparison_eq {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    closedStructureSheafRingComparison i =
      restrictInverseImageTypeHom i ≫
        inverseImageForgetAddInv i
          ((sheafCompose (smallEtaleTopology X') (forget₂ RingCat AddCommGrpCat.{u})).obj
            (structureSheaf X')) ≫
        (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app (structureSheaf X') :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Cancelling the specified additive mate leaves exactly the ring-forgetful
comparisons and the small-versus-spaces inverse-image mate. -/
theorem closedStructureSheafRingComparison_forget {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    closedStructureSheafRingComparison i =
      (restrictSpacesType X).map
          ((spacesRingedToposHom i).toTopos.ringInverseImageForgetIso.hom.app
            (spacesStructureSheaf X')) ≫
        (restrictSpacesType X).map ((spacesRingedToposHom i).toTopos.inverseImage.map
          ((EtaleAdditive.ringExtensionForgetIso X').hom.app (structureSheaf X'))) ≫
        (smallSpacesInverseIso i).hom.app
          ((sheafCompose (smallEtaleTopology X') (forget RingCat.{u})).obj
            (structureSheaf X')) ≫
        (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app
          (structureSheaf X') := by
  simp only [closedStructureSheafRingComparison, restrictInverseImageTypeHom,
    Category.assoc]
  rw [← Category.assoc (inverseImageForgetAddHom i _),
    inverseImageForgetAdd_hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison is the forgetful image of the actual ring-valued
small/spaces inverse-image mate. -/
theorem closedStructureSheafRingComparison_eq_ringMate {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    closedStructureSheafRingComparison i =
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (smallSpacesRingInverseComparison i (structureSheaf X')) := by
  rw [closedStructureSheafRingComparison_forget]
  exact (smallSpacesRingInverseComparison_forget i (structureSheaf X')).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The ring comparison sends a closed-space section to the same section after
the specified `closedStructureSheaf_structureMap` and ring-extension
restriction. -/
theorem closedStructureSheafRingComparison_structureMap {X X' : AlgebraicSpace S}
    (i : X ⟶ X') (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) :
    (ringedToposHom i).structureMap.hom.app U
        ((closedStructureSheafRingComparison i).hom.app U r) =
      ((closedStructureSheaf_structureMap i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
        ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
          (structureSheaf X)).hom.app U) r := by
  have h := congrArg
    (fun k : (EtaleRingedTopos.ringRestriction X).obj (closedStructureSheaf i) ⟶
        structureSheaf X ↦ (k.hom.app U).hom r)
    (smallSpacesRingInverseComparison_structureMap i)
  rw [closedStructureSheafRingComparison_eq_ringMate]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The same fixed comparison is multiplicative on every small chart. -/
theorem closedStructureSheafRingComparison_mul {X X' : AlgebraicSpace S}
    (i : X ⟶ X') (U : (smallEtaleSite X)ᵒᵖ)
    (r s : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) :
    (closedStructureSheafRingComparison i).hom.app U (r * s) =
      @Mul.mul
        (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')).obj.obj U)
        inferInstance ((closedStructureSheafRingComparison i).hom.app U r)
          ((closedStructureSheafRingComparison i).hom.app U s) := by
  rw [closedStructureSheafRingComparison_eq_ringMate]
  change (smallSpacesRingInverseComparison i (structureSheaf X')).hom.app U (r * s) = _
  exact (((smallSpacesRingInverseComparison i (structureSheaf X')).hom.app U).hom.map_mul r s)

universe uA vA uB vB w
section RingedComparisons
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {A : RingedSite.{uA, vA, w}} {B : RingedSite.{uB, vB, w}}
variable [A.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [B.siteTopology.HasSheafCompose (forget RingCat.{w})]
private theorem directPresentation_underlyingMap
    (t : MorphismOfTopoiIn B.siteTopology A.siteTopology)
    (F : Sheaf A.siteTopology RingCat.{w} ⥤ Sheaf B.siteTopology RingCat.{w})
    (e : F ⋙ sheafCompose B.siteTopology (forget RingCat.{w}) ≅
      sheafCompose A.siteTopology (forget RingCat.{w}) ⋙ t.pushforward)
    (d : B.structureSheaf ⟶ F.obj A.structureSheaf)
    (h : Direct.IsRingCompatible (X := A) (Y := B) t F e d) :
    (ofDirectImage t F e d h).underlyingMap =
      (t.adjunction.homEquiv _ _).symm
        ((sheafCompose B.siteTopology (forget RingCat.{w})).map d ≫
          e.hom.app A.structureSheaf) := by
  dsimp only [RingedSite.ToposHom.underlyingMap,
    ofDirectImage, Direct.inverseStructureMap, Direct.inverseMap]
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  dsimp only [Functor.MapRingAdjunction.homEquiv, Functor.MapRingAdjunction.inv]
  ext U x
  change (t.inverseImage.map (𝟙 _) ≫
    (t.adjunction.homEquiv _ _).symm
      ((sheafCompose B.siteTopology (forget RingCat.{w})).map d ≫
        e.hom.app A.structureSheaf)).hom.app U x = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp] <;> rfl

private theorem moduleInverseImageForget_hom_eq_id
    (f : MorphismOfTopoiIn B.siteTopology A.siteTopology)
    (R : Sheaf B.siteTopology RingCat.{w}) (M : SheafOfModules.{w} R) :
    (f.moduleInverseImageForgetIso R).hom.app M = 𝟙 _ := by
  ext U x
  simp only [MorphismOfTopoiIn.moduleInverseImageForgetIso, fromInternalUnderlyingIso,
    MorphismOfTopoiIn.internalModuleInverseImageForgetIso,
    Functor.mapModuleOfFiniteProductsForgetIso, ModuleObjCat.restrictScalarsForgetIso,
    toInternalForgetIso, fromToIso, Comparison.fromToAppIso, Comparison.fromToHom,
    Comparison.fromToInv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.refl_hom, Iso.refl_inv, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, NatIso.ofComponents_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    NatTrans.id_app, ModuleObjects.forget, ModuleObjCat.forget, ModuleObjCat.isoMk,
    Category.assoc] <;> rfl
end RingedComparisons

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem ringedToposHom_underlyingMap_eq {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    (ringedToposHom i).underlyingMap =
      ((morphismOfTopoi i).adjunction.homEquiv _ _).symm
        ((sheafCompose (smallEtaleTopology X') (forget RingCat.{u})).map
          (structureSheafMap i) ≫
            (ringPushforwardForgetIso i).hom.app (structureSheaf X)) := by
  exact directPresentation_underlyingMap (A := ringedSite X) (B := ringedSite X')
    (EtaleRingedTopos.topos i) (EtaleRingedTopos.ringPushforward i)
    (EtaleRingedTopos.forgetIso i) (EtaleRingedTopos.structureMap i)
    (EtaleRingedTopos.structureMap_isRingCompatible i)

set_option backward.isDefEq.respectTransparency false in
/-- The actual reduction has the specified underlying ringed-topos mate. -/
theorem inverseImageStructureAdd_underlying {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    inverseImageForgetAddHom i (smallStructureAdd X') ≫
        (EtaleAdditive.ForgetComparison.forgetAdd X).map
          ((restrictInverseImageIso i).inv ≫ smallClosedReduction i) =
      (ringedToposHom i).underlyingMap := by
  rw [smallClosedReduction_eq_inverseImage_map_counit]
  exact structureSheafMapAdd_counit_underlying i

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Reduction through the inverse-image unit module is the inverse image of
the geometric structure-module map followed by the actual module counit.
All the additive, unit, and small-versus-spaces comparisons are specified. -/
theorem closedReduction_moduleInverseImageCounit {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app
        (SheafOfModules.unit (structureSheaf X')) ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map (unitToForgetAddIso X').hom ≫
          (restrictInverseImageIso i).inv ≫ smallClosedReduction i) ≫
      (toSheafUnderlyingIso X (SheafOfModules.unit (structureSheaf X))).hom =
    (ToInternal.underlying
      ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
        (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
          (Modules.unitToPushforwardObjUnit i) ≫
            moduleInverseImageCounit i (SheafOfModules.unit (structureSheaf X))) := by
  conv_rhs => erw [Functor.map_comp,
    ← moduleInverseImageCounit_additive i (SheafOfModules.unit (structureSheaf X))]
  have hn := (moduleInverseImageAdditiveUnderlyingIso i).hom.naturality
    (Modules.unitToPushforwardObjUnit i)
  change (ToInternal.underlying
      ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
        (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
          (Modules.unitToPushforwardObjUnit i)) ≫
      (moduleInverseImageAdditiveUnderlyingIso i).hom.app _ =
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app _ ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map
          ((SheafOfModules.toSheaf (structureSheaf X')).map
            (Modules.unitToPushforwardObjUnit i))) at hn
  erw [reassoc_of% hn]
  erw [smallClosedReduction_eq_inverseImage_map_counit]
  simp only [structureSheafMapAdd, Functor.map_comp, Category.assoc]
  have hX : (unitToForgetAddIso X).hom = 𝟙 _ := rfl
  have hX' : (unitToForgetAddIso X').hom = 𝟙 _ := rfl
  have hX'inv : (unitToForgetAddIso X').inv = 𝟙 _ := rfl
  simp only [hX, hX', hX'inv, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc] <;> rfl

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem moduleInverseImageAdditiveUnderlyingIso_unit_hom
    {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app
        (SheafOfModules.unit (structureSheaf X')) =
      inverseImageForgetAddHom i (smallStructureAdd X') := by
  simp only [moduleInverseImageAdditiveUnderlyingIso, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  change ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
      (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) ≫
    (morphismOfTopoi i).inverseImage.map (𝟙 _) ≫
      (EtaleAdditive.ForgetComparison.underlyingIso i).hom.app (smallStructureAdd X') = _
  have hf := moduleInverseImageForget_hom_eq_id
    (A := ringedSite X) (B := ringedSite X') (ringedToposHom i).toTopos
    (structureSheaf X') (SheafOfModules.unit (structureSheaf X'))
  simp only [hf, CategoryTheory.Functor.map_id, Category.id_comp]
  exact EtaleAdditive.ForgetComparison.underlyingIso_hom_mate i (smallStructureAdd X')

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- On the unit module the specified additive comparison is the ring
inverse-image forgetful comparison, after the original additive mate. -/
theorem moduleInverseImage_unit_ring_naturality
    {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app
        (SheafOfModules.unit (structureSheaf X')) ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map (unitToForgetAddIso X').hom) ≫
      inverseImageForgetAddInv i (smallStructureAdd X') =
    ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
      (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) := by
  rw [moduleInverseImageAdditiveUnderlyingIso_unit_hom]
  have hu : (unitToForgetAddIso X').hom = 𝟙 _ := rfl
  rw [hu]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [inverseImageForgetAdd_hom_inv_id]
  exact (moduleInverseImageForget_hom_eq_id
    (A := ringedSite X) (B := ringedSite X') (ringedToposHom i).toTopos
    (structureSheaf X') (SheafOfModules.unit (structureSheaf X'))).symm

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The same actual reduction uses the original defining-ideal map before
any scalar extension. Its source is the inverse image of the unit module;
the target comparison is the fixed ring direct-image forgetful map, and
the last arrow is the original topos counit. -/
theorem closedReduction_moduleInverseImage_idealSheafMap {X X' : AlgebraicSpace S}
    (i : X ⟶ X') :
    (moduleInverseImageAdditiveUnderlyingIso i).hom.app
        (SheafOfModules.unit (structureSheaf X')) ≫
      (EtaleAdditive.ForgetComparison.forgetAdd X).map
        ((EtaleAdditive.inverseImage i).map (unitToForgetAddIso X').hom ≫
          (restrictInverseImageIso i).inv ≫ smallClosedReduction i) =
    (ToInternal.underlying
      ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
        (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
          (Hom.idealSheafMap i)) ≫
      ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
        (structureSheaf X')).hom.app _ ≫
      (morphismOfTopoi i).inverseImage.map
        ((ringPushforwardForgetIso i).hom.app (structureSheaf X)) ≫
      (morphismOfTopoi i).adjunction.counit.app
        ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj
          (structureSheaf X)) := by
  have hn := ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
    (structureSheaf X')).hom.naturality (Hom.idealSheafMap i)
  change (ToInternal.underlying
      ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
        (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
          (Hom.idealSheafMap i)) ≫
      ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
        (structureSheaf X')).hom.app _ =
    ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
        (structureSheaf X')).hom.app _ ≫
      (morphismOfTopoi i).inverseImage.map
        ((ToInternal.underlying (structureSheaf X')).map (Hom.idealSheafMap i)) at hn
  erw [reassoc_of% hn]
  have hm : (ToInternal.underlying (structureSheaf X')).map (Hom.idealSheafMap i) =
      (sheafCompose (smallEtaleTopology X') (forget RingCat.{u})).map
        (structureSheafMap i) := by
    ext U r
    rfl
  conv_rhs =>
    arg 2
    erw [← Category.assoc, ← Functor.map_comp, hm,
      ← (morphismOfTopoi i).adjunction.homEquiv_counit,
      ← ringedToposHom_underlyingMap_eq i]
  have hu : (unitToForgetAddIso X').hom = 𝟙 _ := rfl
  conv_rhs =>
    erw [moduleInverseImageForget_hom_eq_id
      (A := ringedSite X) (B := ringedSite X') (ringedToposHom i).toTopos
      (structureSheaf X') (SheafOfModules.unit (structureSheaf X')), Category.id_comp]
  conv_lhs =>
    erw [hu, CategoryTheory.Functor.map_id, Category.id_comp,
      moduleInverseImageAdditiveUnderlyingIso_unit_hom i,
      inverseImageStructureAdd_underlying i]

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual reduction followed by the inverse thickening counit is the
inverse image of the specified additive structure map. -/
theorem closedReduction_toInverseImagePushforward {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    smallClosedReduction i ≫ toInverseImagePushforward i (smallStructureAdd X) =
      (restrictInverseImageIso i).hom ≫
        (EtaleAdditive.inverseImage i).map (structureSheafMapAdd i) := by
  have h := congrArg
    (fun k ↦ (restrictInverseImageIso i).hom ≫ k ≫
      toInverseImagePushforward i (smallStructureAdd X))
    (smallClosedReduction_eq_inverseImage_map_counit i)
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    counit_toInverseImagePushforward] at h
  erw [Category.comp_id] at h
  exact h

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- For a first-order thickening, the counit in the module comparison above
is precisely the specified thickening counit, with its gluing inverse. -/
theorem closedReduction_thickening_counit {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    (restrictInverseImageIso i).inv ≫ smallClosedReduction i =
      (EtaleAdditive.inverseImage i).map (structureSheafMapAdd i) ≫
        (EtaleAdditive.Thickening.counitIso i (smallStructureAdd X)).hom := by
  change (restrictInverseImageIso i).inv ≫ smallClosedReduction i =
    (EtaleAdditive.inverseImage i).map (structureSheafMapAdd i) ≫
      (EtaleAdditive.adjunction i).counit.app (smallStructureAdd X)
  have h := congrArg
    (fun k ↦ (restrictInverseImageIso i).inv ≫ k ≫
      (EtaleAdditive.adjunction i).counit.app (smallStructureAdd X))
    (closedReduction_toInverseImagePushforward i)
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    toInverseImagePushforward_counit] at h
  erw [Category.comp_id] at h
  exact h


/-- The inclusion `C_{X/X'} ⟶ i^{-1} 𝒪_{X'}` of a first-order thickening, obtained
as the geometric inverse image of `I/I² ⟶ 𝒪` after the forgetful comparison
`i_* C ⟶ I/I²` that does not extend scalars. -/
def conormalInclusion {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    (SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i) ⟶
      (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj (closedStructureSheaf i)) :=
  toInverseImagePushforward i
      ((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i)) ≫
    (EtaleAdditive.inverseImage i).map (pushforwardConormalToStructure i) ≫
    (restrictInverseImageIso i).inv

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed ring comparison of the conormal inclusion is the underlying
inverse image of the original linear ideal inclusion. -/
theorem conormalInclusion_ringComparison_eq {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] :
    (EtaleAdditive.ForgetComparison.forgetAdd X).map (conormalInclusion i) ≫
        closedStructureSheafRingComparison i =
      conormalToInverseImageModule i ≫
        (ToInternal.underlying
          ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X'))).map
          (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
            (firstOrderIdealIncl i)) ≫
        ((ringedToposHom i).toTopos.moduleInverseImageForgetIso
          (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) ≫
        (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app
          (structureSheaf X') := by
  rw [← moduleInverseImage_unit_ring_naturality i]
  have hn := (moduleInverseImageAdditiveUnderlyingIso i).hom.naturality
    (firstOrderIdealIncl i)
  simp only [conormalToInverseImageModule, Category.assoc]
  erw [reassoc_of% hn]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [closedStructureSheafRingComparison, ← restrictInverseImageIso_hom_underlying]
  have ht : conormalToInverseImageQuotient i ≫
      (EtaleAdditive.inverseImage i).map
        ((SheafOfModules.toSheaf (structureSheaf X')).map (firstOrderIdealIncl i) ≫
          (unitToForgetAddIso X').hom) =
      conormalInclusion i ≫ (restrictInverseImageIso i).hom := by
    simp only [conormalToInverseImageQuotient, conormalInclusion,
      pushforwardConormalToStructure, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← Functor.map_comp, ← ht]
  simp only [Functor.map_comp, Category.assoc]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse image of the unit module acts by multiplication in
its actual coefficient ring. -/
theorem moduleInverseImage_unit_smul {X X' : AlgebraicSpace S}
    (i : X ⟶ X') (U : (smallEtaleSite X)ᵒᵖ)
    (r : ((ringedToposHom i).toTopos.ringInverseImage.obj
      (structureSheaf X')).obj.obj U)
    (m : (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
      (SheafOfModules.unit (structureSheaf X'))).val.obj U) :
    (((ringedToposHom i).toTopos.moduleInverseImageForgetIso
      (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) ≫
      (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app
        (structureSheaf X')).hom.app U (r • m) =
      @Mul.mul
        (((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')).obj.obj U)
        inferInstance r ((((ringedToposHom i).toTopos.moduleInverseImageForgetIso
        (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) ≫
        (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app
          (structureSheaf X')).hom.app U m) := by
  erw [moduleInverseImageForget_hom_eq_id
    (A := ringedSite X) (B := ringedSite X') (ringedToposHom i).toTopos
    (structureSheaf X') (SheafOfModules.unit (structureSheaf X')), Category.id_comp]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse counit, the module direct-image comparison, and the fixed ring
comparison transport the quotient/ideal inclusion to the actual conormal
inclusion.  This is the scalar bridge used below; it is deliberately a named
proposition rather than an anonymous proof hole. -/
theorem conormalInclusion_ringComparison_transport {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (Hom.conormalSheaf i).val.obj U) :
    (closedStructureSheafRingComparison i).hom.app U
        (@Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U))
          inferInstance r ((conormalInclusion i).hom.app U m)) =
      (closedStructureSheafRingComparison i).hom.app U
        ((conormalInclusion i).hom.app U
          (@SMul.smul ((structureSheaf X).obj.obj U) ((Hom.conormalSheaf i).val.obj U)
            inferInstance (((closedStructureSheaf_structureMap i).hom.app
              ((smallEtaleToSpaces X).op.obj U) ≫
              ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
                (structureSheaf X)).hom.app U) r) m)) := by
  let R := ((ringedToposHom i).toTopos.ringInverseImage.obj (structureSheaf X')).obj.obj U
  let C := (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)
  let q : (Hom.conormalSheaf i).val.obj U →
      (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U :=
    (conormalToInverseImageModule i).hom.app U
  let j := (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).map
    (firstOrderIdealIncl i)).val.app U
  let e : (((ringedToposHom i).toTopos.moduleInverseImage (structureSheaf X')).obj
      (SheafOfModules.unit (structureSheaf X'))).val.obj U → R :=
    (((ringedToposHom i).toTopos.moduleInverseImageForgetIso
      (structureSheaf X')).hom.app (SheafOfModules.unit (structureSheaf X')) ≫
      (ringedToposHom i).toTopos.ringInverseImageForgetIso.inv.app
        (structureSheaf X')).hom.app U
  let c : C → R := (closedStructureSheafRingComparison i).hom.app U
  let a : R := c r
  let b : (structureSheaf X).obj.obj U := (ringedToposHom i).structureMap.hom.app U a
  have he (x : (Hom.conormalSheaf i).val.obj U) :
      c ((conormalInclusion i).hom.app U x) = e (j (q x)) :=
    congrArg (fun k ↦ k.hom.app U x) (conormalInclusion_ringComparison_eq i)
  have hb : b = ((closedStructureSheaf_structureMap i).hom.app
      ((smallEtaleToSpaces X).op.obj U) ≫
      ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
        (structureSheaf X)).hom.app U) r :=
    closedStructureSheafRingComparison_structureMap i U r
  have hq : q (b • m) = a • q m := conormalToInverseImageModule_smul i U a m
  have hj : j (a • q m) = a • j (q m) :=
    firstOrderIdealIncl_inverseImage_smul i U a (q m)
  have hm : e (a • j (q m)) = a * e (j (q m)) :=
    moduleInverseImage_unit_smul i U a (j (q m))
  calc
    _ = a * c ((conormalInclusion i).hom.app U m) := by
      change (closedStructureSheafRingComparison i).hom.app U
        (@Mul.mul C inferInstance r ((conormalInclusion i).hom.app U m)) =
          @Mul.mul R inferInstance
            ((closedStructureSheafRingComparison i).hom.app U r)
            ((closedStructureSheafRingComparison i).hom.app U
              ((conormalInclusion i).hom.app U m))
      rw [closedStructureSheafRingComparison_eq_ringMate]
      exact (((smallSpacesRingInverseComparison i (structureSheaf X')).hom.app U).hom.map_mul
        r ((conormalInclusion i).hom.app U m))
    _ = a * e (j (q m)) := congrArg (fun z : R ↦ a * z) (he m)
    _ = e (j (q (b • m))) := by rw [hq, hj, hm]
    _ = c ((conormalInclusion i).hom.app U (b • m)) := (he (b • m)).symm
    _ = _ := by rw [hb]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual reduction annihilates the conormal inclusion by the fixed counit comparison. -/
theorem conormalInclusion_comp_smallClosedReduction {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsFirstOrderThickening i] :
    conormalInclusion i ≫ smallClosedReduction i = 0 := by
  letI := (EtaleAdditive.adjunction i).isLeftAdjoint
  simp only [conormalInclusion, Category.assoc]
  rw [smallClosedReduction_eq_inverseImage_map_counit]
  rw [← Category.assoc ((EtaleAdditive.inverseImage i).map _), ← Functor.map_comp,
    pushforwardConormalToStructure_comp_actualStructureSheafMapAdd,
    Functor.map_zero, zero_comp, comp_zero]

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported first-order square-zero calculation for the actual conormal
inclusion. -/
theorem conormalInclusion_ringComparison_square_zero {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (m n : (Hom.conormalSheaf i).val.obj U) :
    (closedStructureSheafRingComparison i).hom.app U
        (@Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U))
          inferInstance ((conormalInclusion i).hom.app U m)
            ((conormalInclusion i).hom.app U n)) =
      (0 : ((ringedToposHom i).toTopos.ringInverseImage.obj
        (structureSheaf X')).obj.obj U) := by
  have hred : (smallClosedReduction i).hom.app U
      ((conormalInclusion i).hom.app U m) = 0 := by
    exact congrArg (fun k ↦ k.hom.app U m)
      (conormalInclusion_comp_smallClosedReduction i)
  have hr := congrArg
    (fun k ↦ k.hom.app U ((conormalInclusion i).hom.app U m))
    (smallClosedReduction_underlying i)
  have hscalar : ((closedStructureSheaf_structureMap i).hom.app
      ((smallEtaleToSpaces X).op.obj U) ≫
      ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
        (structureSheaf X)).hom.app U)
      ((conormalInclusion i).hom.app U m) = 0 := hr.symm.trans hred
  have hsmul : @SMul.smul ((structureSheaf X).obj.obj U)
      ((Hom.conormalSheaf i).val.obj U) inferInstance
      (0 : (structureSheaf X).obj.obj U) n = 0 :=
    zero_smul ((structureSheaf X).obj.obj U) n
  have hzero : (closedStructureSheafRingComparison i).hom.app U
      ((conormalInclusion i).hom.app U (0 : (Hom.conormalSheaf i).val.obj U)) =
      (0 : ((ringedToposHom i).toTopos.ringInverseImage.obj
        (structureSheaf X')).obj.obj U) := by
    rw [((conormalInclusion i).hom.app U).hom.map_zero,
      closedStructureSheafRingComparison_eq_ringMate]
    exact ((smallSpacesRingInverseComparison i (structureSheaf X')).hom.app U).hom.map_zero
  rw [conormalInclusion_ringComparison_transport, hscalar]
  exact (congrArg (fun z : (Hom.conormalSheaf i).val.obj U ↦
    (closedStructureSheafRingComparison i).hom.app U
      ((conormalInclusion i).hom.app U z)) hsmul).trans hzero

/-- The conormal inclusion is the inverse counit followed by the inverse image of the supported inclusion and site comparison. -/
theorem conormalInclusion_eq {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    conormalInclusion i =
      toInverseImagePushforward i
          ((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i)) ≫
        (EtaleAdditive.inverseImage i).map (pushforwardConormalToStructure i) ≫
        (restrictInverseImageIso i).inv :=
  rfl

/-- Transport the ambient inclusion to the geometric inclusion using the fixed
quotient comparison, inverse counit, and small-versus-spaces comparison. -/
theorem conormalInclusion_transport {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] :
    conormalToInverseImageQuotient i ≫
        (EtaleAdditive.inverseImage i).map
          ((SheafOfModules.toSheaf (structureSheaf X')).map (firstOrderIdealIncl i) ≫
            (unitToForgetAddIso X').hom) =
      conormalInclusion i ≫ (restrictInverseImageIso i).hom := by
  simp only [conormalToInverseImageQuotient, conormalInclusion,
    pushforwardConormalToStructure, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Recover the actual geometric inclusion section by section from the ambient
inclusion. No ambient preimage or arbitrary comparison is chosen. -/
theorem conormalInclusion_app_transport {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (m : (Hom.conormalSheaf i).val.obj U) :
    (conormalInclusion i).hom.app U m =
      (restrictInverseImageIso i).inv.hom.app U
        (((EtaleAdditive.inverseImage i).map
          ((SheafOfModules.toSheaf (structureSheaf X')).map (firstOrderIdealIncl i) ≫
            (unitToForgetAddIso X').hom)).hom.app U
              ((conormalToInverseImageQuotient i).hom.app U m)) := by
  have h := congrArg (fun k ↦ k ≫ (restrictInverseImageIso i).inv)
    (conormalInclusion_transport i)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact (congrArg (fun k ↦ k.hom.app U m) h).symm
set_option maxRecDepth 4096 in
/-- Exactness at the actual inverse-image structure sheaf. This concerns the
kernel only, and does not assert surjectivity of reduction on sections. -/
theorem conormalInclusion_app_range_eq_kernel {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (z : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) :
    (∃ m : (Hom.conormalSheaf i).val.obj U,
      (conormalInclusion i).hom.app U m = z) ↔
    (closedStructureSheaf_structureMap i).hom.app
      ((smallEtaleToSpaces X).op.obj U) z = 0 := by
  sorry

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- A specified preimage remains a preimage after any chart restriction. -/
theorem conormalInclusion_preimage_restrict {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i]
    {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (m : (Hom.conormalSheaf i).val.obj U)
    (z : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (h : (conormalInclusion i).hom.app U m = z) :
    (conormalInclusion i).hom.app V (((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf i)).obj.map g m) =
      (((EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (closedStructureSheaf i))).obj.map g) z := by
  simpa only [h] using
    (CategoryTheory.NatTrans.naturality_apply (conormalInclusion i).hom g m)

/-- The composite `𝒪_{Y'} ⟶ 𝒪_Y ⟶^D a_* C_{X/X'} ⟶ a_* 𝒪_{X'}`,
transported to the hom-type of `structureMapDifference_restrict`. -/
def factorizationMap {X X' Y Y' B : AlgebraicSpace S} (sY : Y ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y)
    [IsFirstOrderThickening iX]
    (D : Hom.derivations sY ((Modules.pushforward a).obj (Hom.conormalSheaf iX))) :
    (EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY)) ⟶
      (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj (closedStructureSheaf iX)) :=
  pulledRestriction a iY ≫
    (restrictInverseImageIso a).hom ≫
    derivationAdjunct sY a D ≫
    conormalInclusion iX

/-- The factorization is the restriction followed by the site comparison, derivation adjunct and conormal inclusion. -/
theorem factorizationMap_eq {X X' Y Y' B : AlgebraicSpace S} (sY : Y ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y)
    [IsFirstOrderThickening iX]
    (D : Hom.derivations sY ((Modules.pushforward a).obj (Hom.conormalSheaf iX))) :
    factorizationMap sY iX iY a D =
      pulledRestriction a iY ≫
        (restrictInverseImageIso a).hom ≫
        derivationAdjunct sY a D ≫
        conormalInclusion iX :=
  rfl

/-- Sectionwise values of the transported composite through `D.d` and
`conormalInclusion`. -/
def factorizationMap_apply {X X' Y Y' B : AlgebraicSpace S} (sY : Y ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y)
    [IsFirstOrderThickening iX]
    (D : Hom.derivations sY ((Modules.pushforward a).obj (Hom.conormalSheaf iX)))
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY))).obj.obj V) :
    ((EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (closedStructureSheaf iX))).obj.obj V :=
  ConcreteCategory.hom ((factorizationMap sY iX iY a D).hom.app V) x

/-- Section evaluation of the factorization is evaluation of its additive sheaf morphism. -/
theorem factorizationMap_apply_eq {X X' Y Y' B : AlgebraicSpace S} (sY : Y ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y)
    [IsFirstOrderThickening iX]
    (D : Hom.derivations sY ((Modules.pushforward a).obj (Hom.conormalSheaf iX)))
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY))).obj.obj V) :
    factorizationMap_apply sY iX iY a D V x =
      ConcreteCategory.hom ((factorizationMap sY iX iY a D).hom.app V) x :=
  rfl

set_option maxRecDepth 4096 in
/-- A witness derivation recovers the inverse-image difference of `(a')^♯` and
`(b')^♯` as the composite through `D.d` and `conormalInclusion`. -/
theorem exists_differenceDerivation_spec {B X X' Y Y' : AlgebraicSpace S}
    (sY : Y ⟶ B) (sX' : X' ⟶ B) (sY' : Y' ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')
    [IsFirstOrderThickening iX] [IsFirstOrderThickening iY]
    (hY : iY ≫ sY' = sY) (ha : a ≫ sY = iX ≫ sX')
    (ha' : a' ≫ sY' = sX') (hb' : b' ≫ sY' = sX')
    (sqA : CommSq a iX iY a') (sqB : CommSq a iX iY b')
    (hconormal : Hom.Conormal.map sqA = Hom.Conormal.map sqB)
    (D : Hom.derivations sY ((Modules.pushforward a).obj (Hom.conormalSheaf iX)))
    (hD : structureMapDifference_restrict iX iY a a' b' sqA.w.symm sqB.w.symm =
      factorizationMap sY iX iY a D)
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((EtaleAdditive.restriction X).obj
        ((forgetSpacesRing X).obj (inverseImageClosedStructureSheaf a iY))).obj.obj V) :
    ConcreteCategory.hom
        ((structureMapDifference_restrict iX iY a a' b' sqA.w.symm sqB.w.symm).hom.app V) x =
      ConcreteCategory.hom ((conormalInclusion iX).hom.app V)
        (ConcreteCategory.hom ((derivationAdjunct sY a D).hom.app V)
          (ConcreteCategory.hom ((restrictInverseImageIso a).hom.hom.app V)
            (ConcreteCategory.hom ((pulledRestriction a iY).hom.app V) x))) :=
  by
    rw [hD]
    rfl

/-- The additive sheaf of the actual source conormal module. -/
abbrev differenceCoefficient {X X' : AlgebraicSpace S} (iX : X ⟶ X')
    [IsFirstOrderThickening iX] :=
  (SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf iX)

/-- The first-order conormal inclusion is injective on every actual section object. -/
theorem conormalInclusion_app_injective {X X' : AlgebraicSpace S} (iX : X ⟶ X')
    [IsFirstOrderThickening iX] (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Injective (fun m : (differenceCoefficient iX).obj.obj U ↦
      (conormalInclusion iX).hom.app U m) := sorry

private theorem closedStructureSheafRingComparison_app_injective
    {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Injective (fun z : (closedStructureSheaf i).obj.obj
      ((smallEtaleToSpaces X).op.obj U) ↦
      (closedStructureSheafRingComparison i).hom.app U z) := by
  let e := smallSpacesRingTransportIso i (structureSheaf X') ≪≫
    (smallSpacesRingInverseIso i).app (structureSheaf X')
  intro x y h
  rw [closedStructureSheafRingComparison_eq_ringMate] at h
  change (e.hom.hom.app U) x = (e.hom.hom.app U) y at h
  exact (ConcreteCategory.bijective_of_isIso (e.hom.hom.app U)).1 h

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on the actual thickened ring induces the reduced scalar
 action on its conormal ideal. This is a compatibility statement for the
 geometric inclusion, not a choice of module structure. -/
theorem conormalInclusion_app_mul {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) (m : (Hom.conormalSheaf i).val.obj U) :
    @Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) inferInstance r ((conormalInclusion i).hom.app U m) =
      (conormalInclusion i).hom.app U
        (@SMul.smul ((structureSheaf X).obj.obj U) ((Hom.conormalSheaf i).val.obj U)
          inferInstance (((closedStructureSheaf_structureMap i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
          ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
            (structureSheaf X)).hom.app U) r) m) := by
  apply closedStructureSheafRingComparison_app_injective i U
  exact conormalInclusion_ringComparison_transport i U r m

/-- Two sections of the actual first-order conormal ideal multiply to zero. -/
theorem conormalInclusion_app_mul_eq_zero {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (m n : (Hom.conormalSheaf i).val.obj U) :
    @Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) inferInstance
      ((conormalInclusion i).hom.app U m) ((conormalInclusion i).hom.app U n) = (0 : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) := by
  apply closedStructureSheafRingComparison_app_injective i U
  have hzero : (closedStructureSheafRingComparison i).hom.app U
      (0 : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) =
      (0 : ((ringedToposHom i).toTopos.ringInverseImage.obj
        (structureSheaf X')).obj.obj U) := by
    rw [closedStructureSheafRingComparison_eq_ringMate]
    exact ((smallSpacesRingInverseComparison i (structureSheaf X')).hom.app U).hom.map_zero
  exact (conormalInclusion_ringComparison_square_zero i U m n).trans
    hzero.symm

/-- Multiplication by a chosen lift depends only on its actual reduction. -/
theorem conormalInclusion_app_mul_of_reduction_eq {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsFirstOrderThickening i] (U : (smallEtaleSite X)ᵒᵖ)
    (r s : (closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (h : ((closedStructureSheaf_structureMap i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
          ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
            (structureSheaf X)).hom.app U) r = ((closedStructureSheaf_structureMap i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
          ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
            (structureSheaf X)).hom.app U) s)
    (m : (Hom.conormalSheaf i).val.obj U) :
    @Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) inferInstance r ((conormalInclusion i).hom.app U m) =
      @Mul.mul ((closedStructureSheaf i).obj.obj ((smallEtaleToSpaces X).op.obj U)) inferInstance s ((conormalInclusion i).hom.app U m) := by
  rw [conormalInclusion_app_mul, conormalInclusion_app_mul, h]

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
