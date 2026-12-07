module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
import ReasLib.CategoryTheory.Subobject.Image
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Products of ideal sheaves on a commutative ringed site

Ideals are subobjects of the existing structure module. Their product is the image of
the canonical action on the second ideal followed by its inclusion. In particular the
tensor product is not identified with its image. The section interface below gives
inclusions; it does not assert that taking sections preserves sheaf images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.IdealSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

section Maps

set_option backward.isDefEq.respectTransparency false

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Multiplication into the structure module, using the canonical ideal action. -/
def productMap (I K : Subobject (unitModule J O)) :
    (tensorObj (I : ringedSiteModuleCategory J O)
      (K : ringedSiteModuleCategory J O) : ringedSiteModuleCategory J O) ⟶
        unitModule J O :=
  action I (K : ringedSiteModuleCategory J O) ≫ K.arrow

/-- Multiplication expressed using the comparison with the ambient tensor unit. -/
theorem productMap_comp_unitIsoTensorUnit (I K : Subobject (unitModule J O)) :
    productMap I K ≫ (unitIsoTensorUnit (J := J) (𝒪 := O)).hom =
      tensorHom (I.arrow ≫ (unitIsoTensorUnit (J := J) (𝒪 := O)).hom)
        (K.arrow ≫ (unitIsoTensorUnit (J := J) (𝒪 := O)).hom) ≫
          (λ_ (𝟙_ (ringedSiteModuleCategory J O))).hom := by
  simp only [productMap, action, Iso.trans_hom, whiskerRightIso_hom,
    tensorHom_def, comp_whiskerRight, Category.assoc, leftUnitor_naturality]

/-- Swapping the tensor factors preserves multiplication into the structure module. -/
@[reassoc]
theorem productMap_comm (I K : Subobject (unitModule J O)) :
    (β_ (I : ringedSiteModuleCategory J O)
      (K : ringedSiteModuleCategory J O)).hom ≫ productMap K I = productMap I K := by
  apply (cancel_mono (unitIsoTensorUnit (J := J) (𝒪 := O)).hom).mp
  rw [Category.assoc, productMap_comp_unitIsoTensorUnit,
    productMap_comp_unitIsoTensorUnit, ← BraidedCategory.braiding_naturality_assoc]
  rw [braiding_leftUnitor, ← unitors_equal]

/-- Multiplication respects inclusions in the first factor. -/
@[reassoc]
theorem productMap_naturality_left {I I' : Subobject (unitModule J O)} (h : I ≤ I')
    (K : Subobject (unitModule J O)) :
    (Subobject.ofLE I I' h ▷ (K : ringedSiteModuleCategory J O)) ≫
      productMap I' K = productMap I K := by
  simp only [productMap, action, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, Subobject.ofLE_arrow]

/-- Multiplication respects inclusions in the second factor. -/
@[reassoc]
theorem productMap_naturality_right (I : Subobject (unitModule J O))
    {K K' : Subobject (unitModule J O)} (h : K ≤ K') :
    ((I : ringedSiteModuleCategory J O) ◁ Subobject.ofLE K K' h) ≫
      productMap I K' = productMap I K := by
  have hw : ((I : ringedSiteModuleCategory J O) ◁ Subobject.ofLE K K' h) ≫
      action I (K' : ringedSiteModuleCategory J O) =
        action I (K : ringedSiteModuleCategory J O) ≫ Subobject.ofLE K K' h := by
    change ((I : ringedSiteModuleCategory J O) ◁ Subobject.ofLE K K' h) ≫
        (I.arrow ▷ (K' : ringedSiteModuleCategory J O)) ≫
          ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷
            (K' : ringedSiteModuleCategory J O)) ≫
            (λ_ (K' : ringedSiteModuleCategory J O)).hom =
      ((I.arrow ▷ (K : ringedSiteModuleCategory J O)) ≫
        ((unitIsoTensorUnit (J := J) (𝒪 := O)).hom ▷
          (K : ringedSiteModuleCategory J O)) ≫
          (λ_ (K : ringedSiteModuleCategory J O)).hom) ≫ Subobject.ofLE K K' h
    simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
  unfold productMap
  rw [← Category.assoc, hw, Category.assoc, Subobject.ofLE_arrow]

end Maps

section Images

set_option backward.isDefEq.respectTransparency false

variable [HasSheafify J AddCommGrpCat.{w}]

/-- The ideal product is the image subobject of the specified multiplication map. -/
def product (I K : Subobject (unitModule J O)) : Subobject (unitModule J O) :=
  imageSubobject (productMap I K)

/-- The native image factor of the specified multiplication map. -/
def productFactor (I K : Subobject (unitModule J O)) :
    (tensorObj (I : ringedSiteModuleCategory J O)
      (K : ringedSiteModuleCategory J O) : ringedSiteModuleCategory J O) ⟶
        (product I K : ringedSiteModuleCategory J O) :=
  factorThruImageSubobject (productMap I K)

/-- Composing the image factor with the product inclusion recovers multiplication. -/
@[reassoc (attr := simp)]
theorem productFactor_arrow (I K : Subobject (unitModule J O)) :
    productFactor I K ≫ (product I K).arrow = productMap I K :=
  imageSubobject_arrow_comp (productMap I K)

/-- The native factor onto the product image is an epimorphism. -/
instance productFactor_epi (I K : Subobject (unitModule J O)) :
    Epi (productFactor I K) := by
  change Epi (factorThruImageSubobject (productMap I K))
  infer_instance

/-- The two iterated image factors give the same threefold multiplication map,
after the canonical reassociation of the tensor factors. -/
@[reassoc]
theorem productFactor_assoc (I K L : Subobject (unitModule J O)) :
    (productFactor I K ▷ (L : ringedSiteModuleCategory J O)) ≫
        productMap (product I K) L =
      (α_ (I : ringedSiteModuleCategory J O) (K : ringedSiteModuleCategory J O)
        (L : ringedSiteModuleCategory J O)).hom ≫
        ((I : ringedSiteModuleCategory J O) ◁ productFactor K L) ≫
          productMap I (product K L) := by
  apply (cancel_mono (unitIsoTensorUnit (J := J) (𝒪 := O)).hom).mp
  simp only [Category.assoc, productMap_comp_unitIsoTensorUnit,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    productFactor_arrow_assoc]
  conv_lhs => rw [← tensorHom_comp_whiskerRight_assoc]
  conv_rhs => rw [← tensorHom_comp_whiskerLeft_assoc]
  rw [← associator_naturality_assoc, triangle_assoc, ← unitors_equal]

/-- Ideal-sheaf multiplication is commutative. -/
theorem product_comm (I K : Subobject (unitModule J O)) : product I K = product K I := by
  simpa only [product, productMap_comm] using
    (imageSubobject_iso_comp
      (β_ (I : ringedSiteModuleCategory J O) (K : ringedSiteModuleCategory J O)).hom
      (productMap K I))

/-- Ideal-sheaf multiplication is associative. -/
theorem product_assoc (I K L : Subobject (unitModule J O)) :
    product (product I K) L = product I (product K L) := by
  let e := productFactor I K ▷ (L : ringedSiteModuleCategory J O)
  let e' := (I : ringedSiteModuleCategory J O) ◁ productFactor K L
  haveI : Epi e := (inferInstance : Epi ((tensorRight
    (L : ringedSiteModuleCategory J O)).map (productFactor I K)))
  haveI : Epi e' := (inferInstance : Epi ((tensorLeft
    (I : ringedSiteModuleCategory J O)).map (productFactor K L)))
  calc
    product (product I K) L = imageSubobject (e ≫ productMap (product I K) L) := by
      simpa only [product] using
        (imageSubobject_comp_eq_of_epi_left e (productMap (product I K) L)).symm
    _ = imageSubobject ((α_ (I : ringedSiteModuleCategory J O)
        (K : ringedSiteModuleCategory J O) (L : ringedSiteModuleCategory J O)).hom ≫
          e' ≫ productMap I (product K L)) := by
      simp only [e, e', productFactor_assoc]
    _ = imageSubobject (e' ≫ productMap I (product K L)) := imageSubobject_iso_comp _ _
    _ = product I (product K L) := by
      simpa only [product] using
        (imageSubobject_comp_eq_of_epi_left e' (productMap I (product K L)))

/-- The product is contained in the second ideal. -/
theorem product_le_right (I K : Subobject (unitModule J O)) : product I K ≤ K :=
  imageSubobject_le (productMap I K) (action I (K : ringedSiteModuleCategory J O)) rfl

/-- The product is contained in the first ideal. -/
theorem product_le_left (I K : Subobject (unitModule J O)) : product I K ≤ I := by
  rw [product_comm]
  exact product_le_right K I

/-- The canonical inclusion of the product image into the second factor. -/
def productInclusionRight (I K : Subobject (unitModule J O)) :
    (product I K : ringedSiteModuleCategory J O) ⟶
      (K : ringedSiteModuleCategory J O) :=
  Subobject.ofLE (product I K) K (product_le_right I K)

/-- The canonical inclusion of the product image into the first factor. -/
def productInclusionLeft (I K : Subobject (unitModule J O)) :
    (product I K : ringedSiteModuleCategory J O) ⟶
      (I : ringedSiteModuleCategory J O) :=
  Subobject.ofLE (product I K) I (product_le_left I K)

@[reassoc (attr := simp)]
theorem productInclusionRight_comp_arrow (I K : Subobject (unitModule J O)) :
    productInclusionRight I K ≫ K.arrow = (product I K).arrow :=
  Subobject.ofLE_arrow (product_le_right I K)

@[reassoc (attr := simp)]
theorem productInclusionLeft_comp_arrow (I K : Subobject (unitModule J O)) :
    productInclusionLeft I K ≫ I.arrow = (product I K).arrow :=
  Subobject.ofLE_arrow (product_le_left I K)

@[reassoc (attr := simp)]
theorem productFactor_comp_productInclusionRight (I K : Subobject (unitModule J O)) :
    productFactor I K ≫ productInclusionRight I K ≫ K.arrow = productMap I K := by
  rw [productInclusionRight_comp_arrow, productFactor_arrow]

@[reassoc (attr := simp)]
theorem productFactor_comp_productInclusionLeft (I K : Subobject (unitModule J O)) :
    productFactor I K ≫ productInclusionLeft I K ≫ I.arrow = productMap I K := by
  rw [productInclusionLeft_comp_arrow, productFactor_arrow]

/-- The action factors through the actual product image, before inclusion into the structure
module. This equality does not identify a tensor product with its image. -/
@[reassoc (attr := simp)]
theorem productFactor_comp_inclusionRight (I K : Subobject (unitModule J O)) :
    productFactor I K ≫ productInclusionRight I K =
      action I (K : ringedSiteModuleCategory J O) := by
  apply (cancel_mono K.arrow).mp
  rw [Category.assoc, productInclusionRight_comp_arrow, productFactor_arrow]
  rfl

/-- The cokernel of ideal multiplication is the quotient `K / (IK)` by the actual product
image. Both directions are native cokernel descents, using the epimorphism `productFactor`. -/
def productActionCokernelIso (I K : Subobject (unitModule J O)) :
    cokernel (action I (K : ringedSiteModuleCategory J O)) ≅
      cokernel (productInclusionRight I K) :=
  cokernelIsoOfEq (productFactor_comp_inclusionRight I K).symm ≪≫
    cokernelEpiComp (productFactor I K) (productInclusionRight I K)

@[reassoc (attr := simp)]
theorem π_comp_productActionCokernelIso_hom (I K : Subobject (unitModule J O)) :
    cokernel.π (action I (K : ringedSiteModuleCategory J O)) ≫
        (productActionCokernelIso I K).hom =
      cokernel.π (productInclusionRight I K) := by
  simp [productActionCokernelIso]

@[reassoc (attr := simp)]
theorem π_comp_productActionCokernelIso_inv (I K : Subobject (unitModule J O)) :
    cokernel.π (productInclusionRight I K) ≫ (productActionCokernelIso I K).inv =
      cokernel.π (action I (K : ringedSiteModuleCategory J O)) := by
  rw [← π_comp_productActionCokernelIso_hom I K, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- A morphism kills the product image exactly when it kills ideal multiplication. -/
theorem productInclusionRight_comp_eq_zero_iff (I K : Subobject (unitModule J O))
    {M : ringedSiteModuleCategory J O} (g : (K : ringedSiteModuleCategory J O) ⟶ M) :
    productInclusionRight I K ≫ g = 0 ↔
      action I (K : ringedSiteModuleCategory J O) ≫ g = 0 := by
  rw [← productFactor_comp_inclusionRight I K, Category.assoc,
    ← cancel_epi (productFactor I K), comp_zero]

/-- The explicit reassociation and unit removal preceding the first power action. -/
def firstPowerActionFactorIso (I K : Subobject (unitModule J O)) :
    (tensorObj (TensorPower.sheaf O (I : ringedSiteModuleCategory J O) 1)
      (K : ringedSiteModuleCategory J O) : ringedSiteModuleCategory J O) ≅
        tensorObj (I : ringedSiteModuleCategory J O) (K : ringedSiteModuleCategory J O) :=
  (α_ (I : ringedSiteModuleCategory J O) (unitModule J O)
    (K : ringedSiteModuleCategory J O)) ≪≫
    ((I : ringedSiteModuleCategory J O) ◁ᵢ
      (((unitIsoTensorUnit (J := J) (𝒪 := O)) ▷ᵢ
        (K : ringedSiteModuleCategory J O)) ≪≫ λ_ (K : ringedSiteModuleCategory J O)))

@[reassoc (attr := simp)]
theorem firstPowerActionFactorIso_comp_action (I K : Subobject (unitModule J O)) :
    (firstPowerActionFactorIso I K).hom ≫ action I (K : ringedSiteModuleCategory J O) =
      powerAction I (K : ringedSiteModuleCategory J O) 1 := by
  dsimp only [firstPowerActionFactorIso, powerAction, Iso.trans_hom, whiskerLeftIso_hom]
  exact Category.assoc _ _ _

/-- The first power-action quotient is `K / (IK)` for the actual product image. In particular,
at `K = I` this compares the existing power-action conormal presentation with `I / I²`. -/
def powerActionProductCokernelIso (I K : Subobject (unitModule J O)) :
    cokernel (powerAction I (K : ringedSiteModuleCategory J O) 1) ≅
      cokernel (productInclusionRight I K) := by
  letI : Epi (firstPowerActionFactorIso I K).hom := ⟨by
    intro M g h w
    have hw := congrArg (fun f ↦ (firstPowerActionFactorIso I K).inv ≫ f) w
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hw⟩
  exact cokernelIsoOfEq (firstPowerActionFactorIso_comp_action I K).symm ≪≫
    cokernelEpiComp (firstPowerActionFactorIso I K).hom
      (action I (K : ringedSiteModuleCategory J O)) ≪≫
    productActionCokernelIso I K

@[reassoc (attr := simp)]
theorem π_comp_powerActionProductCokernelIso_hom (I K : Subobject (unitModule J O)) :
    cokernel.π (powerAction I (K : ringedSiteModuleCategory J O) 1) ≫
        (powerActionProductCokernelIso I K).hom =
      cokernel.π (productInclusionRight I K) := by
  simp only [powerActionProductCokernelIso, Iso.trans_hom, Category.assoc,
    π_comp_cokernelIsoOfEq_hom_assoc, cokernelEpiComp_hom,
    cokernel.π_desc_assoc, π_comp_productActionCokernelIso_hom]

@[reassoc (attr := simp)]
theorem π_comp_powerActionProductCokernelIso_inv (I K : Subobject (unitModule J O)) :
    cokernel.π (productInclusionRight I K) ≫ (powerActionProductCokernelIso I K).inv =
      cokernel.π (powerAction I (K : ringedSiteModuleCategory J O) 1) := by
  rw [← π_comp_powerActionProductCokernelIso_hom I K, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]



/-- The product is monotone in the first factor. -/
theorem product_mono_left {I I' : Subobject (unitModule J O)} (h : I ≤ I')
    (K : Subobject (unitModule J O)) : product I K ≤ product I' K := by
  simpa only [product, productMap_naturality_left] using
    (imageSubobject_comp_le
      (Subobject.ofLE I I' h ▷ (K : ringedSiteModuleCategory J O)) (productMap I' K))

/-- The product is monotone in the second factor. -/
theorem product_mono_right (I : Subobject (unitModule J O))
    {K K' : Subobject (unitModule J O)} (h : K ≤ K') : product I K ≤ product I K' := by
  simpa only [product, productMap_naturality_right] using
    (imageSubobject_comp_le
      ((I : ringedSiteModuleCategory J O) ◁ Subobject.ofLE K K' h) (productMap I K'))

/-- Simultaneous monotonicity of ideal-sheaf multiplication. -/
theorem product_mono {I I' K K' : Subobject (unitModule J O)}
    (hI : I ≤ I') (hK : K ≤ K') : product I K ≤ product I' K' :=
  (product_mono_left hI K).trans (product_mono_right I' hK)

/-- A section of the product belongs to the first ideal's section ideal. -/
theorem sections_product_le_left (I K : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    sections (product I K) U ≤ sections I U :=
  SheafOfModules.Subobject.sections_mono (product_le_left I K) U

/-- A section of the product belongs to the second ideal's section ideal. -/
theorem sections_product_le_right (I K : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    sections (product I K) U ≤ sections K U :=
  SheafOfModules.Subobject.sections_mono (product_le_right I K) U

end Images

end SheafOfModules.RingedSite.IdealSheaf
