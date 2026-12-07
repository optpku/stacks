module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Multiplication
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {Y : RingedSpace.{u}}

set_option backward.isDefEq.respectTransparency false

/- These categorical calculations are proved before specializing to topological sheaves,
so rewriting does not need to unfold the site/topological-sheaf coercions. -/
private theorem rightUnitFactor_comp {D : Type*} [Category D] [MonoidalCategory D]
    {U A : D} (e : U ≅ 𝟙_ D) (f : A ⟶ U) :
    ((A ◁ᵢ e) ≪≫ ρ_ A).hom ≫ f =
      (f ▷ U) ≫ ((e ▷ᵢ U) ≪≫ λ_ U).hom := by
  have h : (e.hom ▷ U) ≫ (λ_ U).hom = (U ◁ e.hom) ≫ (ρ_ U).hom := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc]
    rw [← leftUnitor_naturality, ← rightUnitor_naturality,
      unitors_equal, whisker_exchange_assoc]
  change ((A ◁ e.hom) ≫ (ρ_ A).hom) ≫ f =
    (f ▷ U) ≫ (e.hom ▷ U) ≫ (λ_ U).hom
  rw [Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc, ← h]

private theorem transThree_hom_comp {D : Type*} [Category D]
    {A B C E F : D} (a : A ≅ B) (b : B ≅ C) (c : C ≅ E)
    (f : E ⟶ F) (g : C ⟶ F) (h : c.hom ≫ f = g) :
    (a ≪≫ b ≪≫ c).hom ≫ f = a.hom ≫ b.hom ≫ g := by
  simp only [Iso.trans_hom, Category.assoc, h]

private theorem multiplicationFactor_comp {D : Type*} [Category D] [MonoidalCategory D]
    {S B A U : D} (a : S ≅ tensorObj A B) (q : B ≅ A) (f : A ⟶ U)
    (m : tensorObj A A ⟶ A) (act : tensorObj A U ⟶ U) (p : B ⟶ U)
    (hm : (A ◁ f) ≫ act = m ≫ f) (hq : q.hom ≫ f = p) :
    (a ≪≫ (A ◁ᵢ q)).hom ≫ (m ≫ f) = a.hom ≫ (A ◁ p) ≫ act := by
  change (a.hom ≫ (A ◁ q.hom)) ≫ (m ≫ f) = _
  rw [Category.assoc, ← hm, ← whiskerLeft_comp_assoc, hq]

private theorem comp_zero_of_image_comparison {D : Type*} [Category D] [HasZeroMorphisms D]
    {A B C E T X : D} (a : A ⟶ B) (i : B ⟶ C) (q : C ⟶ E)
    (s : A ⟶ T) (m : T ⟶ C) (r : T ⟶ X) (j : X ⟶ C) [HasCokernel j]
    (e : E ≅ cokernel j)
    (hm : s ≫ m = a ≫ i) (hr : r ≫ j = m) (hq : q ≫ e.hom = cokernel.π j) :
    a ≫ i ≫ q = 0 := by
  apply (cancel_mono e.hom).mp
  rw [zero_comp, Category.assoc, Category.assoc, hq,
    ← Category.assoc a i, ← hm, Category.assoc, ← hr]
  simp only [Category.assoc, cokernel.condition, comp_zero]

private theorem quotient_comp_zero {D : Type*} [Category D] [HasZeroMorphisms D]
    {A B C E F : D} (p : A ⟶ B) [Epi p] (f : B ⟶ C) (g : C ⟶ E)
    (i : A ⟶ F) [HasCokernel i] (q : F ⟶ C) (r : F ⟶ E) (e : E ≅ cokernel i)
    (hp : p ≫ f = i ≫ q) (hq : q ≫ g = r) (hr : r ≫ e.hom = cokernel.π i) :
    f ≫ g = 0 := by
  apply (cancel_epi p).mp
  rw [comp_zero, ← Category.assoc, hp, Category.assoc, hq]
  apply (cancel_mono e.hom).mp
  rw [zero_comp, Category.assoc, hr, cokernel.condition]

/-- The conormal module `I / I ^ 2` of an ideal sheaf `I` on a ringed space. -/
noncomputable abbrev conormalModule (I : IdealSubobject Y) : Y.Modules :=
  PowerQuotientModule.stage.{u, u, u} I I.toModule 1

/-- The structure module `𝒪_Y / I ^ 2` of the second-order thickening. -/
noncomputable abbrev secondOrderStructureModule (I : IdealSubobject Y) : Y.Modules :=
  PowerQuotientModule.stage.{u, u, u} I (SheafOfModules.unit Y.ringCatSheaf) 2

/-- The quotient structure module `𝒪_Y / I`. -/
noncomputable abbrev quotientStructureModule (I : IdealSubobject Y) : Y.Modules :=
  PowerQuotientModule.stage.{u, u, u} I (SheafOfModules.unit Y.ringCatSheaf) 1

/-- Identification with the quotient by the actual multiplication image `I² ⊆ I`. -/
noncomputable def conormalProductIso (I : IdealSubobject Y) :
    conormalModule I ≅ cokernel (productInclusionRight I I) :=
  powerActionProductCokernelIso I I

@[reassoc (attr := simp)]
theorem projection_comp_conormalProductIso_hom (I : IdealSubobject Y) :
    PowerQuotientModule.projection I I.toModule 1 ≫ (conormalProductIso I).hom =
      cokernel.π (productInclusionRight I I) :=
  π_comp_powerActionProductCokernelIso_hom I I

/-- Remove the structure-module factor on the right of `I ⊗ 𝒪_Y`. -/
noncomputable def conormalUnitFactorIso (I : IdealSubobject Y) :
    (tensorObj I.toModule (SheafOfModules.unit Y.ringCatSheaf) : Y.Modules) ≅
      I.toModule :=
  (I.toModule ◁ᵢ (unitIsoTensorUnit (𝒪 := Y.sheaf))) ≪≫ ρ_ I.toModule

/-- The ideal action on the structure module is its inclusion after removal of the unit. -/
@[reassoc]
theorem conormalUnitFactorIso_comp_arrow (I : IdealSubobject Y) :
    (conormalUnitFactorIso I).hom ≫ I.arrow =
      action I (SheafOfModules.unit Y.ringCatSheaf) := by
  exact rightUnitFactor_comp (unitIsoTensorUnit (𝒪 := Y.sheaf)) I.arrow

/-- The first structure-module power action has source canonically isomorphic to `I`. -/
noncomputable def quotientStructureFactorIso (I : IdealSubobject Y) :
    (tensorObj (TensorPower.sheaf Y.sheaf I.toModule 1)
      (SheafOfModules.unit Y.ringCatSheaf) : Y.Modules) ≅ I.toModule :=
  (α_ I.toModule (SheafOfModules.unit Y.ringCatSheaf)
    (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
    (I.toModule ◁ᵢ (((unitIsoTensorUnit (𝒪 := Y.sheaf)) ▷ᵢ
      (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
        λ_ (SheafOfModules.unit Y.ringCatSheaf))) ≪≫ conormalUnitFactorIso I

@[reassoc]
theorem quotientStructureFactorIso_comp_arrow (I : IdealSubobject Y) :
    (quotientStructureFactorIso I).hom ≫ I.arrow =
      powerAction I (SheafOfModules.unit Y.ringCatSheaf) 1 := by
  exact transThree_hom_comp
    (α_ I.toModule (SheafOfModules.unit Y.ringCatSheaf)
      (SheafOfModules.unit Y.ringCatSheaf))
    (I.toModule ◁ᵢ (((unitIsoTensorUnit (𝒪 := Y.sheaf)) ▷ᵢ
      (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
        λ_ (SheafOfModules.unit Y.ringCatSheaf)))
    (conormalUnitFactorIso I) I.arrow _ (conormalUnitFactorIso_comp_arrow I)

/-- Explicit reassociation and unit removal for the second power acting on `𝒪_Y`.
This uses no inverse obtained from an unproved invertibility assertion. -/
noncomputable def secondOrderProductFactorIso (I : IdealSubobject Y) :
    (tensorObj (TensorPower.sheaf Y.sheaf I.toModule 2)
      (SheafOfModules.unit Y.ringCatSheaf) : Y.Modules) ≅
        tensorObj I.toModule I.toModule :=
  (α_ I.toModule (TensorPower.sheaf Y.sheaf I.toModule 1)
    (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
    (I.toModule ◁ᵢ quotientStructureFactorIso I)

@[reassoc]
theorem secondOrderProductFactorIso_comp_productMap (I : IdealSubobject Y) :
    (secondOrderProductFactorIso I).hom ≫ productMap I I =
      powerAction I (SheafOfModules.unit Y.ringCatSheaf) 2 := by
  exact multiplicationFactor_comp
    (α_ I.toModule (TensorPower.sheaf Y.sheaf I.toModule 1)
      (SheafOfModules.unit Y.ringCatSheaf))
    (quotientStructureFactorIso I) I.arrow (action I I.toModule)
    (action I (SheafOfModules.unit Y.ringCatSheaf)) _
    (action_naturality I I.arrow) (quotientStructureFactorIso_comp_arrow I)

/-- The second-order structure module is the quotient by the actual product image `I²`. -/
noncomputable def secondOrderProductIso (I : IdealSubobject Y) :
    secondOrderStructureModule I ≅ cokernel (product I I).arrow :=
  cokernelIsoOfEq (secondOrderProductFactorIso_comp_productMap I).symm ≪≫
    cokernelEpiComp (secondOrderProductFactorIso I).hom (productMap I I) ≪≫
    cokernelIsoOfEq (productFactor_arrow I I).symm ≪≫
    cokernelEpiComp (productFactor I I) (product I I).arrow

@[reassoc (attr := simp)]
theorem projection_comp_secondOrderProductIso_hom (I : IdealSubobject Y) :
    PowerQuotientModule.projection I (SheafOfModules.unit Y.ringCatSheaf) 2 ≫
        (secondOrderProductIso I).hom = cokernel.π (product I I).arrow := by
  simp [secondOrderProductIso]

/-- The first structure quotient is the cokernel of the given ideal inclusion. -/
noncomputable def quotientStructureCokernelIso (I : IdealSubobject Y) :
    quotientStructureModule I ≅ cokernel I.arrow :=
  cokernelIsoOfEq (quotientStructureFactorIso_comp_arrow I).symm ≪≫
    cokernelEpiComp (quotientStructureFactorIso I).hom I.arrow

@[reassoc (attr := simp)]
theorem projection_comp_quotientStructureCokernelIso_hom (I : IdealSubobject Y) :
    PowerQuotientModule.projection I (SheafOfModules.unit Y.ringCatSheaf) 1 ≫
        (quotientStructureCokernelIso I).hom = cokernel.π I.arrow := by
  simp [quotientStructureCokernelIso]

/-- Multiplication by `I` on itself becomes zero after inclusion into `𝒪_Y` and projection
to `𝒪_Y / I ^ 2`. -/
theorem conormalInclusion_condition (I : IdealSubobject Y) :
    powerAction.{u, u, u} I I.toModule 1 ≫
      I.arrow ≫ PowerQuotientModule.projection.{u, u, u} I
        (SheafOfModules.unit Y.ringCatSheaf) 2 = 0 := by
  exact comp_zero_of_image_comparison (powerAction I I.toModule 1) I.arrow
    (PowerQuotientModule.projection I (SheafOfModules.unit Y.ringCatSheaf) 2)
    (firstPowerActionFactorIso I I).hom (productMap I I)
    (productFactor I I) (product I I).arrow (secondOrderProductIso I)
    (firstPowerActionFactorIso_comp_action_assoc I I I.arrow)
    (productFactor_arrow I I) (projection_comp_secondOrderProductIso_hom I)

/-- The canonical inclusion `I / I ^ 2 ⟶ 𝒪_Y / I ^ 2`. -/
noncomputable def conormalInclusion (I : IdealSubobject Y) :
    conormalModule I ⟶ secondOrderStructureModule I :=
  cokernel.desc (powerAction.{u, u, u} I I.toModule 1)
    (I.arrow ≫ PowerQuotientModule.projection.{u, u, u} I
      (SheafOfModules.unit Y.ringCatSheaf) 2)
    (conormalInclusion_condition I)

@[reassoc (attr := simp)]
theorem projection_comp_conormalInclusion (I : IdealSubobject Y) :
    PowerQuotientModule.projection I I.toModule 1 ≫ conormalInclusion I =
      I.arrow ≫ PowerQuotientModule.projection I
        (SheafOfModules.unit Y.ringCatSheaf) 2 :=
  cokernel.π_desc _ _ _

/-- The canonical projection `𝒪_Y / I ^ 2 ⟶ 𝒪_Y / I`. -/
noncomputable abbrev secondOrderProjection (I : IdealSubobject Y) :
    secondOrderStructureModule I ⟶ quotientStructureModule I :=
  PowerQuotientModule.step.{u, u, u} I (SheafOfModules.unit Y.ringCatSheaf) 1

/-- The inclusion of the quotient by the product image into the structure quotient. -/
noncomputable def productConormalInclusion (I : IdealSubobject Y) :
    cokernel (productInclusionRight I I) ⟶ cokernel (product I I).arrow :=
  cokernel.map (productInclusionRight I I) (product I I).arrow
    (𝟙 _) I.arrow (by simp)

/-- The structure quotient by `I²` projects to the quotient by `I`. -/
noncomputable def productSecondOrderProjection (I : IdealSubobject Y) :
    cokernel (product I I).arrow ⟶ cokernel I.arrow :=
  cokernel.map (product I I).arrow I.arrow
    (productInclusionRight I I) (𝟙 _) (by simp)

/-- The power-action inclusion agrees with the inclusion on the actual product quotients. -/
@[reassoc]
theorem conormalInclusion_comp_productIso (I : IdealSubobject Y) :
    conormalInclusion I ≫ (secondOrderProductIso I).hom =
      (conormalProductIso I).hom ≫ productConormalInclusion I := by
  apply (cancel_epi (PowerQuotientModule.projection I I.toModule 1)).mp
  simp only [← Category.assoc, projection_comp_conormalInclusion,
    projection_comp_conormalProductIso_hom]
  simp only [productConormalInclusion, cokernel.map, Category.assoc,
    projection_comp_secondOrderProductIso_hom, cokernel.π_desc]

/-- The power-action transition agrees with the projection on the actual product quotients. -/
@[reassoc]
theorem secondOrderProjection_comp_cokernelIso (I : IdealSubobject Y) :
    secondOrderProjection I ≫ (quotientStructureCokernelIso I).hom =
      (secondOrderProductIso I).hom ≫ productSecondOrderProjection I := by
  apply (cancel_epi (PowerQuotientModule.projection I
    (SheafOfModules.unit Y.ringCatSheaf) 2)).mp
  simp only [← Category.assoc, secondOrderProjection,
    PowerQuotientModule.projection_comp_step, projection_comp_secondOrderProductIso_hom]
  simp only [productSecondOrderProjection, cokernel.map,
    projection_comp_quotientStructureCokernelIso_hom, cokernel.π_desc, Category.id_comp]

/-- The conormal inclusion followed by the quotient projection is zero. -/
theorem conormalInclusion_comp_secondOrderProjection (I : IdealSubobject Y) :
    conormalInclusion I ≫ secondOrderProjection I = 0 := by
  exact quotient_comp_zero (PowerQuotientModule.projection I I.toModule 1)
    (conormalInclusion I) (secondOrderProjection I) I.arrow
    (PowerQuotientModule.projection I (SheafOfModules.unit Y.ringCatSheaf) 2)
    (PowerQuotientModule.projection I (SheafOfModules.unit Y.ringCatSheaf) 1)
    (quotientStructureCokernelIso I) (projection_comp_conormalInclusion I)
    (PowerQuotientModule.projection_comp_step I (SheafOfModules.unit Y.ringCatSheaf) 1)
    (projection_comp_quotientStructureCokernelIso_hom I)

/-- The canonical row `I / I ^ 2 ⟶ 𝒪_Y / I ^ 2 ⟶ 𝒪_Y / I`. -/
noncomputable def secondOrderThickeningRow (I : IdealSubobject Y) : ShortComplex Y.Modules :=
  ShortComplex.mk (conormalInclusion I) (secondOrderProjection I)
    (conormalInclusion_comp_secondOrderProjection I)

/-- The canonical sequence
`0 ⟶ I / I ^ 2 ⟶ 𝒪_Y / I ^ 2 ⟶ 𝒪_Y / I ⟶ 0` is exact. -/
theorem secondOrderThickeningRow_shortExact (I : IdealSubobject Y) :
    (secondOrderThickeningRow I).ShortExact := sorry

end AlgebraicGeometry.RingedSpace
