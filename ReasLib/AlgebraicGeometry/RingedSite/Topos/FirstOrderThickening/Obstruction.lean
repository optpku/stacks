module

public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Fiber
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.FirstOrderThickening.Solution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Ext
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Cotangent Ext² existence obstruction of a first-order thickening of ringed topoi

A first-order thickening `t`, a morphism `f` of ringed topoi, a module `G`, and a
map `c : f⁻¹J ⟶ G` determine a canonical cotangent Ext² class. It is the connecting
image of the tautological Ext¹ class along the transitivity triangle of `f` and `t`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory HomologicalComplex
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalCommRing
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open SheafOfModules.RingedSite.FirstOrderThickening.Solution
open SheafOfModules.RingedSite.FirstOrderThickening (sameSiteToposHom)
open RingedSite.ToposHom
open scoped DerivedExt RingedSite.ToposHom SheafOfModules.RingedSite

namespace RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [JC.HasSheafCompose (forget RingCat.{u})]
variable [JD.HasSheafCompose (forget RingCat.{u})]
variable [JC.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [JD.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [JC.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [JD.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify JC CommRingCat.{u}]
variable [HasWeakSheafify JD CommRingCat.{u}]
variable [JC.WEqualsLocallyBijective CommRingCat.{u}]
variable [JD.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify JC AddCommGrpCat.{u}]
variable [HasWeakSheafify JD AddCommGrpCat.{u}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable [UnivLE.{u, u}]

-- Local instance justification (defeq pin): pin Q, singleFunctor, and Ext to the reducible standard derived category of the site-presented module category.
attribute [local instance] moduleCategoryHasDerivedCategory
-- Local instance justification (defeq pin): pin ModuleDerived and site-presented Ext to the same standard derived-category localization.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

variable {O : Sheaf JC CommRingCat.{u}}
variable {OB OB' : Sheaf JD CommRingCat.{u}}
variable (t : OB' ⟶ OB) [IsFirstOrderThickening t]
variable (f : ToposHom (ofCommRingSheaf JC O) (ofCommRingSheaf JD OB))
variable (G : SheafOfModules.{u} (ringSheaf JC O))
variable (c : inverseImageIdeal f t ⟶ (SheafOfModules.restrictScalars f.structureMap).obj G)

/-- Identity inverse image of `O_{B'}` recovers `O_{B'}` on the target site. -/
def thickeningSourceIso :
    ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB') ≅ OB' :=
  InternalCommRing.CommRingSheaves.fullyFaithfulForgetRing.preimageIso
    (((sameSiteToposHom t).toTopos.commRingInverseImageForgetRingIso.app OB') ≪≫
      (MorphismOfTopoiIn.ringInverseImageIdIso (J₀ := JD)).app (ringSheaf JD OB'))

/-- Inverse image of `t` as a commutative ring-sheaf map on the source site of `f`. -/
def pulledThickening : f.toTopos.commRingInverseImage.obj OB' ⟶ f.toTopos.commRingInverseImage.obj OB :=
  f.toTopos.commRingInverseImage.map t

/-- Inverse image along `f` preserves first-order thickenings. -/
instance pulled_isFirstOrderThickening :
    IsFirstOrderThickening (pulledThickening t f) :=
  sorry

/-- Inverse image of `thickeningSourceIso.hom` along `f`. -/
def pulledSourceMap :
    f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB') ⟶
      f.toTopos.commRingInverseImage.obj OB' :=
  f.toTopos.commRingInverseImage.map (thickeningSourceIso t).hom

/-- After the identity inverse-image comparison, `pulledStructureMap f (sameSiteToposHom t)` is `pulledSourceMap ≫ pulledThickening`. -/
theorem pulledBaseMap_eq_composite :
    pulledStructureMap f (sameSiteToposHom t) =
      pulledSourceMap t f ≫ pulledThickening t f := by
  unfold pulledStructureMap pulledSourceMap pulledThickening
  rw [← Functor.map_comp]
  congr 1

/-- Additive comparison of `f⁻¹J` with the kernel of `pulledThickening`. -/
def inverseImageIdeal_additiveCompare :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ⟶
      (SheafOfModules.toSheaf (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
        (SheafOfModules.RingedSite.FirstOrderThickening.ideal (pulledThickening t f)) :=
  KernelIdeal.additiveLift (pulledThickening t f) (inverseImageIdeal_toUnit f t)
      (bottomRow f t).zero ≫
    ((pulled_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso inferInstance).inv

set_option backward.isDefEq.respectTransparency false in
/-- Module comparison `f⁻¹J ⟶ Ker(pulled t)`. -/
def inverseImageIdealCompare :
    inverseImageIdeal f t ⟶
      SheafOfModules.RingedSite.FirstOrderThickening.ideal (pulledThickening t f) where
  val :=
    PresheafOfModules.homMk
      ((sheafToPresheaf JC AddCommGrpCat.{u}).map (inverseImageIdeal_additiveCompare t f))
      (fun U r m ↦ by
        let f₀ : ToposHom
            (ofCommRingSheaf JC (f.toTopos.commRingInverseImage.obj OB))
            (ofCommRingSheaf JD OB) :=
          { toTopos := f.toTopos
            structureMap := 𝟙 _ }
        have hcomm : (𝟙 (inverseImageRing f OB')) ≫
            ringSheafMap (pulledThickening t f) =
              inverseImageRingMap f₀ t ≫ f₀.structureMap := by
          change 𝟙 _ ≫ inverseImageRingMap f t = inverseImageRingMap f t ≫ 𝟙 _
          simp
        let g := kerMapOf f₀ t (pulledThickening t f) (𝟙 _) hcomm
        have hmap : (SheafOfModules.toSheaf (inverseImageRing f OB)).map g =
            inverseImageIdeal_additiveCompare t f := by
          change kerMapAdditive f₀ t (pulledThickening t f) (𝟙 _) hcomm ≫
            (SheafOfModules.restrictScalarsCompToSheaf f₀.structureMap).inv.app _ = _
          simp only [SheafOfModules.restrictScalarsCompToSheaf, Iso.refl_inv,
            NatTrans.id_app, Category.comp_id]
          unfold kerMapAdditive
          have hid : SheafOfModules.unitUnderlyingMap (𝟙 (inverseImageRing f OB')) =
              𝟙 _ :=
            (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map_id _
          have hunit : inverseImageIdeal_toUnit f₀ t ≫
              SheafOfModules.unitUnderlyingMap (𝟙 (inverseImageRing f₀ OB')) =
                inverseImageIdeal_toUnit f t := by
            change inverseImageIdeal_toUnit f t ≫
              SheafOfModules.unitUnderlyingMap (𝟙 (inverseImageRing f OB')) = _
            rw [hid, Category.comp_id]
          simp only [hunit, Category.comp_id, inverseImageIdeal_additiveCompare]
          exact Category.comp_id _
        change (inverseImageIdeal_additiveCompare t f).hom.app U
            (((inverseImageIdeal f t).val.obj U).isModule.smul r m) =
          ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
            (pulledThickening t f)).val.obj U).isModule.smul r
              ((inverseImageIdeal_additiveCompare t f).hom.app U m)
        rw [← hmap]
        exact (g.val.app U).hom.map_smul r m)

/-- The additive inclusion of `f⁻¹J` is killed by the inverse-image ring map of `t`. -/
theorem inverseImageIdeal_toUnit_comp_unitUnderlyingMap :
    inverseImageIdeal_toUnit f t ≫
      SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t) = 0 :=
  (bottomRow f t).zero

set_option backward.isDefEq.respectTransparency false in
/-- The kernel-ideal inclusion of `pulledThickening`, after forgetting to the source ring, is
killed by the inverse-image ring map of `t`. -/
theorem pulled_ι_comp_unitUnderlyingMap :
    (((pulled_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
          inferInstance).hom ≫
        (SheafOfModules.toSheaf
            (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
          (KernelIdeal.ι (pulledThickening t f))) ≫
      SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t) = 0 := by
  rw [Category.assoc]
  have h :
      (SheafOfModules.toSheaf
        (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
          (KernelIdeal.ι (pulledThickening t f)) ≫
        SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t) = 0 := by
    change (SheafOfModules.toSheaf
      (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
        (KernelIdeal.ι (pulledThickening t f)) ≫
      (SheafOfModules.toSheaf
        (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
          (KernelIdeal.map (pulledThickening t f)) = 0
    rw [← Functor.map_comp, KernelIdeal.ι_comp_map, Functor.map_zero]
  rw [h, comp_zero]

/-- Additive reverse comparison of `Ker(pulled t)` with the kernel of the inverse-image ring
map of `t`. -/
def inverseImageIdeal_additiveCompare_inv :
    (SheafOfModules.toSheaf (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
        (SheafOfModules.RingedSite.FirstOrderThickening.ideal (pulledThickening t f)) ⟶
      kernel (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) :=
  kernel.lift (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t))
    (((pulled_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
        inferInstance).hom ≫
      (SheafOfModules.toSheaf
          (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
        (KernelIdeal.ι (pulledThickening t f)))
    (pulled_ι_comp_unitUnderlyingMap t f)

/-- Canonical kernel lift of the additive inclusion of `f⁻¹J`. -/
def inverseImageIdeal_toKernel :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ⟶
      kernel (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) :=
  kernel.lift (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t))
    (inverseImageIdeal_toUnit f t) (inverseImageIdeal_toUnit_comp_unitUnderlyingMap t f)

/-- The additive inclusion of `f⁻¹J` is a monomorphism. -/
instance inverseImageIdeal_toUnit_mono :
    Mono (inverseImageIdeal_toUnit f t) :=
  (bottomRow_shortExact f t).mono_f

/-- Kernel-comparison isomorphism of `f⁻¹J` with the kernel of the inverse-image ring map
of `t`. The inverse is the unique factorization of `kernel.ι` through the kernel inclusion
`inverseImageIdeal_toUnit`, not a sectionwise preimage. -/
def inverseImageIdeal_toKernelIso :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ≅
      kernel (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) :=
  (ShortComplex.ShortExact.fIsKernel (bottomRow_shortExact f t)).conePointUniqueUpToIso
    (limit.isLimit
      (parallelPair (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) 0))

set_option backward.isDefEq.respectTransparency false in
/-- The forward map of `inverseImageIdeal_toKernelIso` is the canonical kernel lift. -/
theorem inverseImageIdeal_toKernelIso_hom :
    (inverseImageIdeal_toKernelIso t f).hom = inverseImageIdeal_toKernel t f := by
  apply (cancel_mono (kernel.ι
    (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)))).1
  rw [inverseImageIdeal_toKernel, kernel.lift_ι]
  exact IsLimit.conePointUniqueUpToIso_hom_comp
      (ShortComplex.ShortExact.fIsKernel (bottomRow_shortExact f t))
      (limit.isLimit
        (parallelPair (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) 0))
      WalkingParallelPair.zero

/-- Reverse comparison of the kernel of the inverse-image ring map with `f⁻¹J`. -/
def inverseImageIdeal_ofKernel :
    kernel (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) ⟶
      (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) :=
  (inverseImageIdeal_toKernelIso t f).inv

set_option backward.isDefEq.respectTransparency false in
/-- The two additive kernel comparisons are inverse before imposing module linearity. -/
theorem inverseImageIdeal_additiveCompare_inverse :
    inverseImageIdeal_additiveCompare t f ≫
        (inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f) = 𝟙 _ ∧
      (inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f) ≫
        inverseImageIdeal_additiveCompare t f = 𝟙 _ := by
  constructor
  ·
    apply (cancel_mono (inverseImageIdeal_toKernelIso t f).hom).1
    simp only [Category.assoc, inverseImageIdeal_ofKernel, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
    apply (cancel_mono (kernel.ι
      (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)))).1
    rw [inverseImageIdeal_toKernelIso_hom]
    simp [inverseImageIdeal_additiveCompare, inverseImageIdeal_additiveCompare_inv,
      inverseImageIdeal_toKernel, Category.assoc]
    exact KernelIdeal.additiveLift_comp_ι _ _ _
  ·
    have hi : (inverseImageIdeal_toKernelIso t f).inv ≫ inverseImageIdeal_toUnit f t =
        kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) := by
      calc
        _ = (inverseImageIdeal_toKernelIso t f).inv ≫
            ((inverseImageIdeal_toKernelIso t f).hom ≫
              kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t))) := by
          rw [inverseImageIdeal_toKernelIso_hom, inverseImageIdeal_toKernel, kernel.lift_ι]
        _ = _ := by simp
    apply (cancel_mono
      (((pulled_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
          inferInstance).hom ≫
        (SheafOfModules.toSheaf
          (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
          (KernelIdeal.ι (pulledThickening t f)))).1
    simp [inverseImageIdeal_additiveCompare, inverseImageIdeal_additiveCompare_inv,
      inverseImageIdeal_ofKernel, Category.assoc, KernelIdeal.additiveLift_comp_ι]
    erw [hi, kernel.lift_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Module reverse comparison `Ker(pulled t) ⟶ f⁻¹J`. -/
def inverseImageIdealCompare_inv :
    SheafOfModules.RingedSite.FirstOrderThickening.ideal (pulledThickening t f) ⟶
      inverseImageIdeal f t where
  val :=
    PresheafOfModules.homMk
      ((sheafToPresheaf JC AddCommGrpCat.{u}).map
        (inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f))
      (fun U r m ↦ by
        let e₀ :
            (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ≅
              (SheafOfModules.toSheaf
                (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
                  (SheafOfModules.RingedSite.FirstOrderThickening.ideal
                    (pulledThickening t f)) :=
          { hom := inverseImageIdeal_additiveCompare t f
            inv := inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f
            hom_inv_id := (inverseImageIdeal_additiveCompare_inverse t f).1
            inv_hom_id := (inverseImageIdeal_additiveCompare_inverse t f).2 }
        let e := ((sheafToPresheaf JC AddCommGrpCat.{u}).mapIso e₀).app U
        have hinv (x) : e.hom (e.inv x) = x :=
          congrArg (fun k ↦ k.hom.app U x) e₀.inv_hom_id
        apply (ConcreteCategory.bijective_of_isIso e.hom).1
        change e.hom (e.inv
            (((SheafOfModules.RingedSite.FirstOrderThickening.ideal
              (pulledThickening t f)).val.obj U).isModule.smul r m)) =
          e.hom (((inverseImageIdeal f t).val.obj U).isModule.smul r (e.inv m))
        rw [hinv]
        change ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
            (pulledThickening t f)).val.obj U).isModule.smul r m =
          (inverseImageIdealCompare t f).val.app U
            (((inverseImageIdeal f t).val.obj U).isModule.smul r (e.inv m))
        calc
          _ = ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
              (pulledThickening t f)).val.obj U).isModule.smul r (e.hom (e.inv m)) := by
            rw [hinv]
          _ = _ := ((inverseImageIdealCompare t f).val.app U).hom.map_smul r (e.inv m) |>.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Identification of `f⁻¹J` with the kernel module of `pulledThickening`. -/
def inverseImageIdealIso :
    inverseImageIdeal f t ≅
      SheafOfModules.RingedSite.FirstOrderThickening.ideal (pulledThickening t f) where
  hom := inverseImageIdealCompare t f
  inv := inverseImageIdealCompare_inv t f
  hom_inv_id := by
    apply (SheafOfModules.toSheaf (inverseImageRing f OB)).map_injective
    change inverseImageIdeal_additiveCompare t f ≫
      (inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f) = 𝟙 _
    apply (cancel_mono (inverseImageIdeal_toKernelIso t f).hom).1
    simp only [Category.assoc, inverseImageIdeal_ofKernel, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
    apply (cancel_mono (kernel.ι
      (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)))).1
    rw [inverseImageIdeal_toKernelIso_hom]
    simp [inverseImageIdeal_additiveCompare, inverseImageIdeal_additiveCompare_inv,
      inverseImageIdeal_toKernel, Category.assoc]
    exact KernelIdeal.additiveLift_comp_ι _ _ _
  inv_hom_id := by
    have hi : (inverseImageIdeal_toKernelIso t f).inv ≫ inverseImageIdeal_toUnit f t =
        kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) := by
      calc
        _ = (inverseImageIdeal_toKernelIso t f).inv ≫
            ((inverseImageIdeal_toKernelIso t f).hom ≫
              kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t))) := by
          rw [inverseImageIdeal_toKernelIso_hom, inverseImageIdeal_toKernel, kernel.lift_ι]
        _ = _ := by simp
    apply (SheafOfModules.toSheaf
      (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).map_injective
    change (inverseImageIdeal_additiveCompare_inv t f ≫ inverseImageIdeal_ofKernel t f) ≫
      inverseImageIdeal_additiveCompare t f = 𝟙 _
    apply (cancel_mono
      (((pulled_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
          inferInstance).hom ≫
        (SheafOfModules.toSheaf
          (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB'))).map
          (KernelIdeal.ι (pulledThickening t f)))).1
    simp [inverseImageIdeal_additiveCompare, inverseImageIdeal_additiveCompare_inv,
      inverseImageIdeal_ofKernel, Category.assoc, KernelIdeal.additiveLift_comp_ι]
    erw [hi, kernel.lift_ι]

/-- Restriction of scalars along `f.structureMap` agrees with restriction along
`commRingStructureMap f`. -/
def restrictScalarsCompare :
    (SheafOfModules.restrictScalars f.structureMap).obj G ≅
      (restrictionAlong (commRingStructureMap f)).obj G := by
  change (SheafOfModules.restrictScalars f.structureMap).obj G ≅
    (SheafOfModules.restrictScalars (ringSheafOfCommMap (commRingStructureMap f))).obj G
  rw [commRingStructureMap_forget]
  have h : f.toTopos.commRingInverseImageForgetRingIso.hom.app OB = 𝟙 _ := by
    simp [MorphismOfTopoiIn.commRingInverseImageForgetRingIso,
      InternalCommRing.toInternalForgetRingIso, InternalCommRing.fromInternalForgetRingIso,
      Functor.mapCommRingOfFiniteProductsForgetRingIso]
    repeat first | erw [Functor.map_id] | erw [Category.id_comp]
    erw [f.toTopos.internalRingInverseImage.map_id]
    erw [(InternalRing.fromInternal (J := JC)).map_id, Category.id_comp]
    rfl
  erw [h, Category.id_comp]
  exact Iso.refl _

/-- The coefficient map of the pulled same-site equation, as a map out of `Ker(pulled t)`. -/
def coeffSameSite :
    (pulled_isFirstOrderThickening t f).isSquareZero.targetModule
        (KernelIdeal.quotientComparison_isIso (pulledThickening t f)) ⟶
      (restrictionAlong (commRingStructureMap f)).obj G :=
  (inverseImageIdealIso t f).inv ≫ c ≫ (restrictScalarsCompare f G).hom

/-- Inverse image along `f` of the identity thickening of `t` remains first-order. -/
instance pulledBaseMap_isFirstOrderThickening :
    IsFirstOrderThickening (pulledStructureMap f (sameSiteToposHom t)) := by
  rw [pulledBaseMap_eq_composite]
  let e := f.toTopos.commRingInverseImage.mapIso (thickeningSourceIso t)
  change IsFirstOrderThickening (e.hom ≫ pulledThickening t f)
  refine { isLocallySurjective := inferInstance, isSquareZero := ?_ }
  intro U
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  have hx' : e.hom.hom.app U x ∈ KernelIdeal.sectionIdeal (pulledThickening t f) U := hx
  have hy' : e.hom.hom.app U y ∈ KernelIdeal.sectionIdeal (pulledThickening t f) U := hy
  have hxy := Ideal.mul_mem_mul hx' hy'
  rw [← pow_two, (pulled_isFirstOrderThickening t f).isSquareZero U] at hxy
  apply (ConcreteCategory.bijective_of_isIso (e.hom.hom.app U)).1
  change (e.hom.hom.app U).hom (x * y) = (e.hom.hom.app U).hom 0
  simpa only [Ideal.mem_bot, map_mul, map_zero] using hxy

/-- Additive inclusion of `f⁻¹J` into the unit of the source of `pulledStructureMap f (sameSiteToposHom t)`. -/
private def inverseImageIdeal_toUnitBase :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ⟶
      (SheafOfModules.toSheaf
          (ringSheaf JC
            (f.toTopos.commRingInverseImage.obj
              ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).obj
        (SheafOfModules.unit
          (ringSheaf JC
            (f.toTopos.commRingInverseImage.obj
              ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))) :=
  inverseImageIdeal_toUnit f t ≫
    SheafOfModules.unitUnderlyingMap
      (ringSheafMap (f.toTopos.commRingInverseImage.map (thickeningSourceIso t).inv))

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of `f⁻¹J` is killed by `pulledStructureMap f (sameSiteToposHom t)`. -/
private theorem inverseImageIdeal_toUnitBase_comp :
    inverseImageIdeal_toUnitBase t f ≫
      SheafOfModules.unitUnderlyingMap
        (ringSheafMap (pulledStructureMap f (sameSiteToposHom t))) = 0 := by
  have h :
      f.toTopos.commRingInverseImage.map (thickeningSourceIso t).inv ≫
        pulledStructureMap f (sameSiteToposHom t) = pulledThickening t f := by
    rw [pulledBaseMap_eq_composite]
    simp [pulledSourceMap, ← Functor.map_comp]
  change (inverseImageIdeal_toUnit f t ≫
    (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map
      ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).map
        (f.toTopos.commRingInverseImage.map (thickeningSourceIso t).inv))) ≫
    (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map
      ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).map
        (pulledStructureMap f (sameSiteToposHom t))) = 0
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]
  exact inverseImageIdeal_toUnit_comp_unitUnderlyingMap t f

/-- Additive comparison of `f⁻¹J` with the kernel of `pulledStructureMap f (sameSiteToposHom t)`. -/
private def inverseImageIdeal_additiveCompareBase :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ⟶
      (SheafOfModules.toSheaf
          (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
        (SheafOfModules.RingedSite.FirstOrderThickening.ideal
          (pulledStructureMap f (sameSiteToposHom t))) :=
  KernelIdeal.additiveLift (pulledStructureMap f (sameSiteToposHom t))
    (inverseImageIdeal_toUnitBase t f) (inverseImageIdeal_toUnitBase_comp t f) ≫
    ((pulledBaseMap_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
      inferInstance).inv

set_option backward.isDefEq.respectTransparency false in
/-- Module comparison `f⁻¹J ⟶ Ker(pulledBaseMap)`. -/
private def inverseImageIdealCompareBase :
    inverseImageIdeal f t ⟶
      SheafOfModules.RingedSite.FirstOrderThickening.ideal
        (pulledStructureMap f (sameSiteToposHom t)) where
  val :=
    PresheafOfModules.homMk
      ((sheafToPresheaf JC AddCommGrpCat.{u}).map
        (inverseImageIdeal_additiveCompareBase t f))
      (fun U r m ↦ by
        let φ : SheafOfModules.RingedSite.FirstOrderThickening.Hom
            (pulledStructureMap f (sameSiteToposHom t)) (pulledThickening t f) :=
          { hom := f.toTopos.commRingInverseImage.map (thickeningSourceIso t).inv
            comm := by
              rw [pulledBaseMap_eq_composite]
              simp [pulledSourceMap, ← Functor.map_comp] }
        have h : inverseImageIdeal_additiveCompareBase t f =
            (SheafOfModules.toSheaf (inverseImageRing f OB)).map
              (inverseImageIdealCompare t f ≫ φ.idealMap) := by
          apply (cancel_mono
            (((pulledBaseMap_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
                inferInstance).hom ≫
              (SheafOfModules.toSheaf
                (ringSheaf JC
                  (f.toTopos.commRingInverseImage.obj
                    ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
                (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t))))).1
          change inverseImageIdeal_additiveCompareBase t f ≫ _ =
            (inverseImageIdeal_additiveCompare t f ≫ φ.idealMap_toSheaf) ≫ _
          simp only [inverseImageIdeal_additiveCompareBase, inverseImageIdeal_additiveCompare,
            SheafOfModules.RingedSite.FirstOrderThickening.Hom.idealMap_toSheaf,
            Category.assoc, Iso.inv_hom_id_assoc, KernelIdeal.additiveLift_comp_ι,
            KernelIdeal.additiveLift_comp_ι_assoc, inverseImageIdeal_toUnitBase, φ]
        change (inverseImageIdeal_additiveCompareBase t f).hom.app U
            (((inverseImageIdeal f t).val.obj U).isModule.smul r m) =
          ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
            (pulledStructureMap f (sameSiteToposHom t))).val.obj U).isModule.smul r
              ((inverseImageIdeal_additiveCompareBase t f).hom.app U m)
        rw [h]
        exact ((inverseImageIdealCompare t f ≫ φ.idealMap).val.app U).hom.map_smul r m)

/-- The additive inclusion of `f⁻¹J` into the source of `pulledStructureMap f (sameSiteToposHom t)` is a monomorphism. -/
private instance inverseImageIdeal_toUnitBase_mono :
    Mono (inverseImageIdeal_toUnitBase t f) := by
  letI : Mono (inverseImageIdeal_toUnit f t) := inverseImageIdeal_toUnit_mono t f
  unfold inverseImageIdeal_toUnitBase SheafOfModules.unitUnderlyingMap
  change Mono (inverseImageIdeal_toUnit f t ≫
    ((sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).mapIso
      ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).mapIso
        (f.toTopos.commRingInverseImage.mapIso (thickeningSourceIso t)).symm)).hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The kernel-ideal inclusion of `pulledStructureMap f (sameSiteToposHom t)` vanishes on the cokernel of
`inverseImageIdeal_toUnitBase`. -/
private theorem inverseImageIdeal_ι_comp_toUnitBase_coker :
    ((SheafOfModules.toSheaf
        (ringSheaf JC
          (f.toTopos.commRingInverseImage.obj
            ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
      (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t)))) ≫
      cokernel.π (inverseImageIdeal_toUnitBase t f) = 0 := by
  let e := (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).mapIso
    ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).mapIso
      (f.toTopos.commRingInverseImage.mapIso (thickeningSourceIso t)))
  let j := (SheafOfModules.toSheaf
    (ringSheaf JC
      (f.toTopos.commRingInverseImage.obj
        ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
      (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t)))
  have hb : inverseImageIdeal_toUnitBase t f ≫ e.hom = inverseImageIdeal_toUnit f t := by
    change (inverseImageIdeal_toUnit f t ≫ e.inv) ≫ e.hom = inverseImageIdeal_toUnit f t
    simp
  have he : e.hom ≫ SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t) =
      SheafOfModules.unitUnderlyingMap
        (ringSheafMap (pulledStructureMap f (sameSiteToposHom t))) := by
    change (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map
        ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).map
          (pulledSourceMap t f)) ≫
      (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map
        ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).map
          (pulledThickening t f)) =
      (sheafCompose JC (forget₂ RingCat.{u} AddCommGrpCat.{u})).map
        ((sheafCompose JC (forget₂ CommRingCat.{u} RingCat.{u})).map
          (pulledStructureMap f (sameSiteToposHom t)))
    rw [← Functor.map_comp, ← Functor.map_comp, ← pulledBaseMap_eq_composite]
  have hj : (j ≫ e.hom) ≫
      SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t) = 0 := by
    rw [Category.assoc, he]
    change (SheafOfModules.toSheaf
      (ringSheaf JC
        (f.toTopos.commRingInverseImage.obj
          ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
        (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t))) ≫
      (SheafOfModules.toSheaf
        (ringSheaf JC
          (f.toTopos.commRingInverseImage.obj
            ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
        (KernelIdeal.map (pulledStructureMap f (sameSiteToposHom t))) = 0
    rw [← Functor.map_comp, KernelIdeal.ι_comp_map, Functor.map_zero]
  have hi : (inverseImageIdeal_toKernelIso t f).inv ≫ inverseImageIdeal_toUnit f t =
      kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t)) := by
    calc
      _ = (inverseImageIdeal_toKernelIso t f).inv ≫
          ((inverseImageIdeal_toKernelIso t f).hom ≫
            kernel.ι (SheafOfModules.unitUnderlyingMap (inverseImageRingMap f t))) := by
        rw [inverseImageIdeal_toKernelIso_hom, inverseImageIdeal_toKernel, kernel.lift_ι]
      _ = _ := by simp
  let k := kernel.lift _ (j ≫ e.hom) hj ≫ (inverseImageIdeal_toKernelIso t f).inv
  have hk : k ≫ inverseImageIdeal_toUnitBase t f = j := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc]
    erw [hb]
    simp [k, Category.assoc]
    erw [hi, kernel.lift_ι]
  change j ≫ cokernel.π (inverseImageIdeal_toUnitBase t f) = 0
  rw [← hk, Category.assoc, cokernel.condition, comp_zero]

/-- Reverse of `KernelIdeal.additiveLift` for `pulledStructureMap f (sameSiteToposHom t)`: the unique factorization of
the kernel-ideal inclusion through `inverseImageIdeal_toUnitBase`. -/
private def inverseImageIdeal_additiveLiftBase_inv :
    (SheafOfModules.toSheaf
        (ringSheaf JC
          (f.toTopos.commRingInverseImage.obj
            ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).obj
      (KernelIdeal.sheaf (pulledStructureMap f (sameSiteToposHom t))) ⟶
      (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) :=
  CategoryTheory.Abelian.monoLift (inverseImageIdeal_toUnitBase t f)
    ((SheafOfModules.toSheaf
        (ringSheaf JC
          (f.toTopos.commRingInverseImage.obj
            ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
      (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t))))
    (inverseImageIdeal_ι_comp_toUnitBase_coker t f)

/-- Kernel-comparison isomorphism of `f⁻¹J` with the kernel module of `pulledStructureMap f (sameSiteToposHom t)`. -/
private def inverseImageIdeal_additiveCompareBaseIso :
    (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) ≅
      (SheafOfModules.toSheaf
          (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
        (SheafOfModules.RingedSite.FirstOrderThickening.ideal
          (pulledStructureMap f (sameSiteToposHom t))) where
  hom := inverseImageIdeal_additiveCompareBase t f
  inv :=
    ((pulledBaseMap_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
        inferInstance).hom ≫
      inverseImageIdeal_additiveLiftBase_inv t f
  hom_inv_id := by
    apply (cancel_mono (inverseImageIdeal_toUnitBase t f)).1
    simp only [inverseImageIdeal_additiveCompareBase, Category.assoc,
      Iso.inv_hom_id_assoc, inverseImageIdeal_additiveLiftBase_inv,
      Abelian.monoLift_comp, KernelIdeal.additiveLift_comp_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono
      (((pulledBaseMap_isFirstOrderThickening t f).isSquareZero.targetModuleForgetIso
          inferInstance).hom ≫
        (SheafOfModules.toSheaf
          (ringSheaf JC
            (f.toTopos.commRingInverseImage.obj
              ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB')))).map
          (KernelIdeal.ι (pulledStructureMap f (sameSiteToposHom t))))).1
    simp only [inverseImageIdeal_additiveCompareBase, Category.assoc,
      Iso.inv_hom_id_assoc, inverseImageIdeal_additiveLiftBase_inv,
      Abelian.monoLift_comp, KernelIdeal.additiveLift_comp_ι, Category.id_comp]

/-- The forward map of `inverseImageIdeal_additiveCompareBaseIso` is the additive comparison. -/
private theorem inverseImageIdeal_additiveCompareBaseIso_hom :
    (inverseImageIdeal_additiveCompareBaseIso t f).hom =
      inverseImageIdeal_additiveCompareBase t f :=
  rfl

/-- Additive reverse comparison of `Ker(pulledBaseMap)` with `f⁻¹J`. -/
private def inverseImageIdeal_additiveCompareBase_inv :
    (SheafOfModules.toSheaf
        (ringSheaf JC (f.toTopos.commRingInverseImage.obj OB))).obj
      (SheafOfModules.RingedSite.FirstOrderThickening.ideal
        (pulledStructureMap f (sameSiteToposHom t))) ⟶
      (SheafOfModules.toSheaf (inverseImageRing f OB)).obj (inverseImageIdeal f t) :=
  (inverseImageIdeal_additiveCompareBaseIso t f).inv

set_option backward.isDefEq.respectTransparency false in
/-- Module reverse comparison `Ker(pulledBaseMap) ⟶ f⁻¹J`. -/
private def inverseImageIdealCompareBase_inv :
    SheafOfModules.RingedSite.FirstOrderThickening.ideal
        (pulledStructureMap f (sameSiteToposHom t)) ⟶
      inverseImageIdeal f t where
  val :=
    PresheafOfModules.homMk
      ((sheafToPresheaf JC AddCommGrpCat.{u}).map
        (inverseImageIdeal_additiveCompareBase_inv t f))
      (fun U r m ↦ by
        let e := ((sheafToPresheaf JC AddCommGrpCat.{u}).mapIso
          (inverseImageIdeal_additiveCompareBaseIso t f)).app U
        have hinv (x) : e.hom (e.inv x) = x :=
          congrArg (fun k ↦ k.hom.app U x)
            (inverseImageIdeal_additiveCompareBaseIso t f).inv_hom_id
        apply (ConcreteCategory.bijective_of_isIso e.hom).1
        change e.hom (e.inv
            (((SheafOfModules.RingedSite.FirstOrderThickening.ideal
              (pulledStructureMap f (sameSiteToposHom t))).val.obj U).isModule.smul r m)) =
          e.hom (((inverseImageIdeal f t).val.obj U).isModule.smul r (e.inv m))
        rw [hinv]
        change ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
            (pulledStructureMap f (sameSiteToposHom t))).val.obj U).isModule.smul r m =
          (inverseImageIdealCompareBase t f).val.app U
            (((inverseImageIdeal f t).val.obj U).isModule.smul r (e.inv m))
        calc
          _ = ((SheafOfModules.RingedSite.FirstOrderThickening.ideal
              (pulledStructureMap f (sameSiteToposHom t))).val.obj U).isModule.smul r (e.hom (e.inv m)) := by
            rw [hinv]
          _ = _ := ((inverseImageIdealCompareBase t f).val.app U).hom.map_smul r (e.inv m) |>.symm)

/-- The coefficient map of `pulledStructureMap f (sameSiteToposHom t)`, as a map out of `Ker(pulledBaseMap)`. -/
@[no_expose] def coeffPulledBase :
    (pulledBaseMap_isFirstOrderThickening t f).isSquareZero.targetModule
        (KernelIdeal.quotientComparison_isIso
          (pulledStructureMap f (sameSiteToposHom t))) ⟶
      (restrictionAlong (commRingStructureMap f)).obj G :=
  inverseImageIdealCompareBase_inv t f ≫ c ≫ (restrictScalarsCompare f G).hom

/-- The tautological Ext¹ class of `pulledStructureMap f (sameSiteToposHom t)` after the coefficient map `c`. -/
def xiPrimeNaive :
    Ext⁽(1 : ℤ)⁾((SheafOfModules.RingedSite.SameSite.pullbackDerived (commRingStructureMap f)).obj
        (DerivedCategory.Q.obj
          (NaiveCotangent.obj
            (f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB'))
            (Under.mk (pulledStructureMap f (sameSiteToposHom t))))),
      DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ 0).obj G)) :=
  SheafOfModules.RingedSite.FirstOrderThickening.extOne_map
    (extendCoeff (pulledStructureMap f (sameSiteToposHom t))
      (pulledBaseMap_isFirstOrderThickening t f).isSquareZero (commRingStructureMap f) G
      (coeffPulledBase t f G c))
    (selfExtensionClass (pulledStructureMap f (sameSiteToposHom t))
      (pulledBaseMap_isFirstOrderThickening t f).isSquareZero)

/-- Cochain map `L(pulledBaseMap) ⟶ NL(pulledBaseMap)`. -/
def toNaivePulledBase :
    CotangentComplex.obj
        (f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB'))
        (Under.mk (pulledStructureMap f (sameSiteToposHom t))) ⟶
      NaiveCotangent.obj
        (f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB'))
        (Under.mk (pulledStructureMap f (sameSiteToposHom t))) :=
  CotangentComplex.toNaive
    (f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB'))
    (Under.mk (pulledStructureMap f (sameSiteToposHom t)))

/-- Comparison `Lf^* L[t] ⟶ Lf^* NL[t]` obtained from `toNaive` of `pulledStructureMap f (sameSiteToposHom t)`. -/
def toPullbackNaive :
    pullbackCotangent f (sameSiteToposHom t) ⟶
      (SheafOfModules.RingedSite.SameSite.pullbackDerived (commRingStructureMap f)).obj
        (DerivedCategory.Q.obj
          (NaiveCotangent.obj
            (f.toTopos.commRingInverseImage.obj ((sameSiteToposHom t).toTopos.commRingInverseImage.obj OB'))
            (Under.mk (pulledStructureMap f (sameSiteToposHom t))))) :=
  (CotangentComplex.tensorDerivedIso
    (pulledStructureMap f (sameSiteToposHom t)) (commRingStructureMap f)).inv ≫
    (SheafOfModules.RingedSite.SameSite.pullbackDerived (commRingStructureMap f)).map
      (DerivedCategory.Q.map (toNaivePulledBase t f))

/-- The canonical Ext¹ class ξ' of `Lf^* L[t]` with coefficients `G`. -/
def xiPrime :
    Ext⁽(1 : ℤ)⁾(pullbackCotangent f (sameSiteToposHom t), coeffSingle G) :=
  ShiftedHom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (toPullbackNaive t f))
    (xiPrimeNaive t f G c) (add_zero (1 : ℤ))

/-- `xiPrime` is the image of the tautological class of `t` along `c`, transported
from `NL` to `L`. -/
theorem xiPrime_spec :
    xiPrime t f G c =
      ShiftedHom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (toPullbackNaive t f))
        (SheafOfModules.RingedSite.FirstOrderThickening.extOne_map
          (extendCoeff (pulledStructureMap f (sameSiteToposHom t))
            (pulledBaseMap_isFirstOrderThickening t f).isSquareZero (commRingStructureMap f) G
            (coeffPulledBase t f G c))
          (selfExtensionClass (pulledStructureMap f (sameSiteToposHom t))
            (pulledBaseMap_isFirstOrderThickening t f).isSquareZero))
        (add_zero (1 : ℤ)) :=
  rfl

/-- The canonical Ext² existence obstruction of the two-site first-order deformation equation. -/
def existenceObstruction :
    Ext⁽(2 : ℤ)⁾(DerivedCategory.Q.obj (commRingCotangentComplex f), coeffSingle G) :=
  ShiftedHom.comp
    (RingedSite.ToposHom.connectingMap f (sameSiteToposHom t))
    (xiPrime t f G c) rfl

/-- `existenceObstruction` is the connecting image of the tautological class of `t` along `c`. -/
theorem existenceObstruction_spec :
    existenceObstruction t f G c =
      ShiftedHom.comp
        (RingedSite.ToposHom.connectingMap f (sameSiteToposHom t))
        (ShiftedHom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (toPullbackNaive t f))
          (xiPrimeNaive t f G c) (add_zero (1 : ℤ))) rfl :=
  rfl

/-- The cotangent obstruction vanishes exactly when a compatible first-order deformation exists. -/
theorem existenceObstruction_eq_zero_iff :
    existenceObstruction t f G c = 0 ↔ Nonempty (Solution t f G c) := sorry

end RingedSite.FirstOrderThickening
