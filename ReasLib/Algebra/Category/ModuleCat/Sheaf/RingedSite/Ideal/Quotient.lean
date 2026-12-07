module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Conormal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients by ideal sheaves on a ringed site

The quotient of a ring sheaf by an ideal sheaf is obtained by sheafifying the presheaf of
sectionwise quotients.  The section objects, restriction maps, projections, and change-of-rings
maps are explicit data; functoriality and naturality are isolated as named proof obligations.
Quotients by ideal powers carry maps for every inequality of exponents, hence canonical inverse
systems of presheaves and sheaves, whose successive kernels own the associated graded pieces.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O O' : Sheaf J CommRingCat.{w}}

namespace IdealPower

/-- Some uniform power of the ideal sheaf `I` annihilates every section of `F`. -/
@[stacks 0GLY "annihilation condition"]
def IsAnnihilated
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory J O) : Prop :=
  ∃ n : ℕ, ∀ U : Cᵒᵖ,
    IdealSheaf.sections I U ^ n ≤
      Module.annihilator (O.obj.obj U) (F.val.obj U)

/-- Unfolding the uniform ideal-power annihilation predicate. -/
theorem isAnnihilated_iff
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory J O) :
    IsAnnihilated I F ↔
      ∃ n : ℕ, ∀ U : Cᵒᵖ,
        IdealSheaf.sections I U ^ n ≤
          Module.annihilator (O.obj.obj U) (F.val.obj U) := Iff.rfl

end IdealPower

namespace IdealSheaf.Quotient

/-- The section object of the quotient presheaf `O / I`. -/
noncomputable abbrev sections
    (I : Subobject (unitModule J O)) (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (O.obj.obj U ⧸ IdealSheaf.sections I U)

/-- The restriction map on the sectionwise quotient presheaf `O / I`. -/
noncomputable def restriction
    (I : Subobject (unitModule J O)) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sections I U ⟶ sections I V :=
  CommRingCat.ofHom <|
    Ideal.quotientMap (IdealSheaf.sections I V) (O.obj.map f).hom
      (IdealSheaf.sections_le_comap I f)

/-- Identity restrictions act identically on sectionwise quotients. -/
theorem restriction_id
    (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    restriction I (𝟙 U) = 𝟙 (sections I U) := by
  ext x
  change Ideal.Quotient.mk _ (O.obj.map (𝟙 U) x) = Ideal.Quotient.mk _ x
  exact congrArg (Ideal.Quotient.mk _) (CategoryTheory.congr_fun (O.obj.map_id U) x)

/-- Composite restrictions act by the composite map on sectionwise quotients. -/
theorem restriction_comp
    (I : Subobject (unitModule J O)) {U V W : Cᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) :
    restriction I (f ≫ g) =
      restriction I f ≫ restriction I g := by
  ext x
  change Ideal.Quotient.mk _ (O.obj.map (f ≫ g) x) =
    Ideal.Quotient.mk _ (O.obj.map g (O.obj.map f x))
  exact congrArg (Ideal.Quotient.mk _) (CategoryTheory.congr_fun (O.obj.map_comp f g) x)

/-- The presheaf of commutative rings whose sections are `O(U) / I(U)`. -/
noncomputable def presheaf
    (I : Subobject (unitModule J O)) : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := sections I U
  map f := restriction I f
  map_id U := restriction_id I U
  map_comp f g := restriction_comp I f g

/-- The quotient projection on one object of the site. -/
noncomputable def sectionProjection
    (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    O.obj.obj U ⟶ sections I U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

/-- The sectionwise quotient projections commute with restrictions. -/
theorem sectionProjection_naturality
    (I : Subobject (unitModule J O)) {U V : Cᵒᵖ} (f : U ⟶ V) :
    O.obj.map f ≫ sectionProjection I V =
      sectionProjection I U ≫ restriction I f := by
  ext x
  rfl

/-- The presheaf-level quotient projection `O ⟶ O / I`. -/
noncomputable def presheafProjection
    (I : Subobject (unitModule J O)) : O.obj ⟶ presheaf I where
  app U := sectionProjection I U
  naturality {_ _} f := sectionProjection_naturality I f

/-- A section of `I` maps to zero under a sheaf map whose kernel contains `I`. -/
theorem map_eq_zero_of_mem
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) (U : Cᵒᵖ)
    {x : O.obj.obj U} (hx : x ∈ IdealSheaf.sections I U) :
    alpha.hom.app U x = 0 := by
  have hx' := IdealSheaf.sections_mono hI U hx
  rw [KernelIdeal.sections_eq_sectionIdeal] at hx'
  exact hx'

/-- The sectionwise map out of `O(U) / I(U)` induced by a sheaf map annihilating `I`. -/
noncomputable def sectionLift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) (U : Cᵒᵖ) :
    sections I U ⟶ O'.obj.obj U :=
  CommRingCat.ofHom <|
    Ideal.Quotient.lift (IdealSheaf.sections I U) (alpha.hom.app U).hom
      (fun x hx => map_eq_zero_of_mem I alpha hI U hx)

/-- The sectionwise quotient projection followed by its induced lift is the original map. -/
@[reassoc]
theorem sectionProjection_comp_sectionLift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) (U : Cᵒᵖ) :
    sectionProjection I U ≫ sectionLift I alpha hI U =
      alpha.hom.app U := by
  ext x
  rfl

/-- The sectionwise quotient lifts commute with restriction maps. -/
theorem sectionLift_naturality
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    restriction I f ≫ sectionLift I alpha hI V =
      sectionLift I alpha hI U ≫ O'.obj.map f := by
  ext x
  exact CategoryTheory.congr_fun (alpha.hom.naturality f) x

/-- The presheaf map out of `O / I` induced by a sheaf map annihilating `I`. -/
noncomputable def presheafLift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) :
    presheaf I ⟶ O'.obj where
  app U := sectionLift I alpha hI U
  naturality {_ _} f := sectionLift_naturality I alpha hI f

/-- The presheaf quotient projection followed by its induced lift is the original map. -/
@[reassoc]
theorem presheafProjection_comp_lift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) :
    presheafProjection I ≫ presheafLift I alpha hI = alpha.hom := by
  ext U x
  rfl

section QuotientSheaf

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The quotient sheaf of commutative rings `O / I`. -/
@[stacks 0GLY "quotient sheaf"]
noncomputable abbrev sheaf
    (I : Subobject (unitModule J O)) : Sheaf J CommRingCat.{w} :=
  PresheafOfModules.commRingSheafification J (presheaf I)

/-- The canonical quotient projection `O ⟶ O / I`. -/
noncomputable def projection
    (I : Subobject (unitModule J O)) : O ⟶ sheaf I :=
  { hom := presheafProjection I ≫
      CategoryTheory.toSheafify J (presheaf I) }

/-- The sheaf map out of `O / I` induced by a sheaf map annihilating `I`. Its data is the
sectionwise quotient eliminator followed by the sheafification universal map. -/
@[stacks 01HP "ideal-sheaf quotient eliminator"]
noncomputable def lift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) :
    sheaf I ⟶ O' :=
  { hom := CategoryTheory.sheafifyLift J
      (presheafLift I alpha hI) O'.property }

/-- The quotient projection followed by the induced sheaf lift is the original map. -/
@[reassoc, simp]
theorem projection_comp_lift
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) :
    projection I ≫ lift I alpha hI = alpha := by
  apply Sheaf.hom_ext
  change (presheafProjection I ≫ toSheafify J (presheaf I)) ≫
    sheafifyLift J (presheafLift I alpha hI) O'.property = alpha.hom
  rw [Category.assoc, toSheafify_sheafifyLift, presheafProjection_comp_lift]

/-- A map out of the quotient sheaf is determined by its composite with the quotient
projection. -/
theorem lift_unique
    (I : Subobject (unitModule J O)) (alpha : O ⟶ O')
    (hI : I ≤ KernelIdeal.subobject alpha) (beta : sheaf I ⟶ O')
    (hbeta : projection I ≫ beta = alpha) :
    beta = lift I alpha hI := by
  apply Sheaf.hom_ext
  apply sheafifyLift_unique J _ O'.property beta.hom
  ext U x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun k : O ⟶ O' => k.hom.app U x) hbeta

/-- The quotient projection of a sheaf of rings by an ideal sheaf is locally surjective. -/
@[stacks 0H2K "locally surjective quotient projection"]
instance projection_isLocallySurjective
    (I : Subobject (unitModule J O)) :
    Sheaf.IsLocallySurjective (projection I) := sorry

/-- The kernel ideal of the quotient projection is the original ideal subobject. -/
@[simp, stacks 0H2K "kernel of the quotient projection"]
theorem kernelIdealSubobject_projection
    (I : Subobject (unitModule J O)) :
    KernelIdeal.subobject (projection I) = I := sorry

section ProductModule

omit [HasWeakSheafify J CommRingCat.{w}]

open CategoryTheory.Limits

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]

/-- The ideal quotient `K / (IK)`, using the inclusion of the actual multiplication image.
For `K = I` this is the ambient-module presentation of the conormal `I / I²`. -/
abbrev productModule (I K : Subobject (unitModule J O)) :
    ringedSiteModuleCategory J O :=
  cokernel (productInclusionRight I K)

/-- Projection to the quotient by the product image. -/
abbrev productModuleProjection (I K : Subobject (unitModule J O)) :
    (K : ringedSiteModuleCategory J O) ⟶ productModule I K :=
  cokernel.π (productInclusionRight I K)

open CategoryTheory.MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
/-- The ideal `I` acts trivially on `K / (IK)`. At `K = I` this is the
sheaf-level annihilation of the conormal module `I / I²`. -/
theorem action_productModule_eq_zero (I K : Subobject (unitModule J O)) :
    action I (productModule I K) = 0 := by
  letI : PreservesColimitsOfShape WalkingSpan
      (tensorLeft (I : ringedSiteModuleCategory J O)) :=
    tensorLeftPreservesColimitsOfShape (I : ringedSiteModuleCategory J O)
  apply (cancel_epi ((tensorLeft (I : ringedSiteModuleCategory J O)).map
    (productModuleProjection I K))).mp
  rw [comp_zero, action_naturality]
  exact (productInclusionRight_comp_eq_zero_iff I K _).mp (cokernel.condition _)

/-- Descent to `K / (IK)` for a map annihilating ideal multiplication. -/
def productModuleDesc (I K : Subobject (unitModule J O))
    {M : ringedSiteModuleCategory J O} (g : (K : ringedSiteModuleCategory J O) ⟶ M)
    (h : action I (K : ringedSiteModuleCategory J O) ≫ g = 0) :
    productModule I K ⟶ M :=
  cokernel.desc (productInclusionRight I K) g
    ((productInclusionRight_comp_eq_zero_iff I K g).mpr h)

@[reassoc (attr := simp)]
theorem productModuleProjection_comp_desc (I K : Subobject (unitModule J O))
    {M : ringedSiteModuleCategory J O} (g : (K : ringedSiteModuleCategory J O) ⟶ M)
    (h : action I (K : ringedSiteModuleCategory J O) ≫ g = 0) :
    productModuleProjection I K ≫ productModuleDesc I K g h = g := by
  apply cokernel.π_desc

theorem productModuleDesc_unique (I K : Subobject (unitModule J O))
    {M : ringedSiteModuleCategory J O} (g : (K : ringedSiteModuleCategory J O) ⟶ M)
    (h : action I (K : ringedSiteModuleCategory J O) ≫ g = 0)
    (f : productModule I K ⟶ M) (hf : productModuleProjection I K ≫ f = g) :
    f = productModuleDesc I K g h := by
  apply (cancel_epi (productModuleProjection I K)).mp
  rw [hf, productModuleProjection_comp_desc]

/-- Product-image inclusions commute with inclusions in both factors. -/
@[reassoc]
theorem productInclusionRight_naturality
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    productInclusionRight I K ≫ Subobject.ofLE K K' hK =
      Subobject.ofLE (product I K) (product I' K') (product_mono hI hK) ≫
        productInclusionRight I' K' := by
  apply (cancel_mono K'.arrow).mp
  simp [productInclusionRight]

/-- The map `K / (IK) ⟶ K' / (I'K')` induced by inclusions of both ideals. -/
def productModuleMap
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    productModule I K ⟶ productModule I' K' :=
  cokernel.map (productInclusionRight I K) (productInclusionRight I' K')
    (Subobject.ofLE (product I K) (product I' K') (product_mono hI hK))
    (Subobject.ofLE K K' hK) (productInclusionRight_naturality hI hK)

@[reassoc (attr := simp)]
theorem productModuleProjection_comp_map
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    productModuleProjection I K ≫ productModuleMap hI hK =
      Subobject.ofLE K K' hK ≫ productModuleProjection I' K' := by
  simp [productModuleMap, productModuleProjection, cokernel.map]

/-- The map on action cokernels induced by the same inclusions, expressed as an actual
cokernel descent of the inclusion `K ⟶ K'`. -/
def actionCokernelMap
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    cokernel (action I (K : ringedSiteModuleCategory J O)) ⟶
      cokernel (action I' (K' : ringedSiteModuleCategory J O)) :=
  cokernel.desc _
    (Subobject.ofLE K K' hK ≫ cokernel.π (action I' (K' : ringedSiteModuleCategory J O)))
    (by
      rw [← productFactor_comp_inclusionRight I K, Category.assoc,
        ← Category.assoc (productInclusionRight I K),
        productInclusionRight_naturality hI hK]
      simp only [Category.assoc]
      rw [(productInclusionRight_comp_eq_zero_iff I' K' _).mpr (cokernel.condition _)]
      simp)

/-- The image/action comparison is natural in both ideal inclusions. -/
@[reassoc]
theorem productActionCokernelIso_naturality
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    actionCokernelMap hI hK ≫ (productActionCokernelIso I' K').hom =
      (productActionCokernelIso I K).hom ≫ productModuleMap hI hK := by
  apply (cancel_epi (cokernel.π (action I (K : ringedSiteModuleCategory J O)))).mp
  simp [actionCokernelMap, ← Category.assoc, productModuleProjection]
  rw [Category.assoc, π_comp_productActionCokernelIso_hom I' K']

/-- The induced map on first power-action quotients. Both comparison directions are explicit
cokernel maps, so this also supplies the naturality of the conormal comparison. -/
def firstPowerCokernelMap
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    cokernel (powerAction I (K : ringedSiteModuleCategory J O) 1) ⟶
      cokernel (powerAction I' (K' : ringedSiteModuleCategory J O) 1) :=
  (powerActionProductCokernelIso I K).hom ≫ productModuleMap hI hK ≫
    (powerActionProductCokernelIso I' K').inv

@[reassoc (attr := simp)]
theorem π_comp_firstPowerCokernelMap
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    cokernel.π (powerAction I (K : ringedSiteModuleCategory J O) 1) ≫
        firstPowerCokernelMap hI hK =
      Subobject.ofLE K K' hK ≫
        cokernel.π (powerAction I' (K' : ringedSiteModuleCategory J O) 1) := by
  simp only [firstPowerCokernelMap, ← Category.assoc]
  rw [π_comp_powerActionProductCokernelIso_hom I K]
  change (productModuleProjection I K ≫ productModuleMap hI hK) ≫ _ = _
  rw [productModuleProjection_comp_map, Category.assoc,
    π_comp_powerActionProductCokernelIso_inv I' K']

@[reassoc]
theorem powerActionProductCokernelIso_naturality
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    firstPowerCokernelMap hI hK ≫ (powerActionProductCokernelIso I' K').hom =
      (powerActionProductCokernelIso I K).hom ≫ productModuleMap hI hK := by
  simp [firstPowerCokernelMap, Category.assoc]

namespace KernelConormal

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable (π : O ⟶ O')

/-- The sheafification of the ordinary sectionwise kernel conormal modules. -/
abbrev source : ringedSiteModuleCategory J O :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj
    (PresheafOfModules.KernelCotangent.presheaf π.hom)

/-- The canonical section map into the associated conormal sheaf. -/
abbrev unit : PresheafOfModules.KernelCotangent.presheaf π.hom ⟶ (source π).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).unit.app _

/-- Project an ordinary kernel element to the quotient by the sheaf product image. -/
def generator (U : Cᵒᵖ) :
    KernelIdeal.sectionIdeal π U →ₗ[O.obj.obj U]
      (productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.obj U :=
  ((productModuleProjection (KernelIdeal.subobject π)
    (KernelIdeal.subobject π)).val.app U).hom.comp (KernelIdeal.sectionsIso π U).inv.hom

/-- Products of two kernel sections vanish in the quotient by the product image. -/
theorem generator_mul (U : Cᵒᵖ) (x y : KernelIdeal.sectionIdeal π U) :
    generator π U (x * y) = 0 := by sorry

/-- Quotient elimination on each object, sending `[x]` to the class of the kernel section `x`. -/
def comparisonApp (U : Cᵒᵖ) :
    PresheafOfModules.KernelCotangent.obj π.hom U ⟶
      (productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.obj U :=
  ModuleCat.ofHom (Ideal.Cotangent.lift (generator π U) (generator_mul π U))

@[simp]
theorem comparisonApp_toCotangent (U : Cᵒᵖ) (x : KernelIdeal.sectionIdeal π U) :
    comparisonApp π U ((KernelIdeal.sectionIdeal π U).toCotangent x) =
      generator π U x := rfl

/-- The quotient eliminators commute with restriction. -/
theorem comparisonApp_naturality {U V : Cᵒᵖ} (i : U ⟶ V) :
    (PresheafOfModules.KernelCotangent.presheaf π.hom).map i ≫
        (ModuleCat.restrictScalars ((ringSheaf J O).obj.map i).hom).map
          (comparisonApp π V) =
      comparisonApp π U ≫
        (productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.map i := by
  ext x
  obtain ⟨x, rfl⟩ := (KernelIdeal.sectionIdeal π U).toCotangent_surjective x
  change (productModuleProjection _ _).val.app V
    ((KernelIdeal.sectionsIso π V).inv
      ⟨O.obj.map i x, PresheafOfModules.KernelCotangent.ideal_le_comap π.hom i x.2⟩) =
    (productModule _ _).val.map i
      ((productModuleProjection _ _).val.app U ((KernelIdeal.sectionsIso π U).inv x))
  rw [← PresheafOfModules.naturality_apply (productModuleProjection
    (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val i]
  apply congrArg ((productModuleProjection
    (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.app V)
  apply KernelIdeal.ιApp_injective π V
  have hv (W : Cᵒᵖ) (z : KernelIdeal.sectionIdeal π W) :
      KernelIdeal.ιApp π W ((KernelIdeal.sectionsIso π W).inv z) = z.val := by
    rw [← KernelIdeal.sectionsIso_hom_coe]
    exact congrArg Subtype.val (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso π W) z)
  rw [hv]
  change _ = (KernelIdeal.ι π).val.app V
    ((KernelIdeal.sheaf π).val.map i ((KernelIdeal.sectionsIso π U).inv x))
  rw [PresheafOfModules.naturality_apply (KernelIdeal.ι π).val i]
  change O.obj.map i x.val =
    O.obj.map i (KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv x))
  exact congrArg (O.obj.map i) (hv U x).symm

/-- The canonical comparison before sheafification. -/
def comparisonPresheaf : PresheafOfModules.KernelCotangent.presheaf π.hom ⟶
    (productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val where
  app := comparisonApp π
  naturality := comparisonApp_naturality π

/-- The canonical comparison from sectionwise conormals to the sheaf conormal. -/
def comparison : source π ⟶
    productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).homEquiv _ _).symm
    (comparisonPresheaf π)

/-- Map a kernel section to its ordinary conormal class and then to the associated sheaf. -/
def inverseGeneratorApp (U : Cᵒᵖ) : (KernelIdeal.sheaf π).val.obj U ⟶ (source π).val.obj U :=
  (KernelIdeal.sectionsIso π U).hom ≫
    ModuleCat.ofHom (KernelIdeal.sectionIdeal π U).toCotangent ≫ (unit π).app U

/-- The kernel-class map commutes with restriction. -/
theorem inverseGeneratorApp_naturality {U V : Cᵒᵖ} (i : U ⟶ V) :
    (KernelIdeal.sheaf π).val.map i ≫
        (ModuleCat.restrictScalars ((ringSheaf J O).obj.map i).hom).map
          (inverseGeneratorApp π V) =
      inverseGeneratorApp π U ≫ (source π).val.map i := by
  ext x
  change (unit π).app V ((KernelIdeal.sectionIdeal π V).toCotangent
    ((KernelIdeal.sectionsIso π V).hom ((KernelIdeal.sheaf π).val.map i x))) =
    (source π).val.map i ((unit π).app U
      ((KernelIdeal.sectionIdeal π U).toCotangent ((KernelIdeal.sectionsIso π U).hom x)))
  trans (unit π).app V ((PresheafOfModules.KernelCotangent.presheaf π.hom).map i
    ((KernelIdeal.sectionIdeal π U).toCotangent ((KernelIdeal.sectionsIso π U).hom x)))
  · apply congrArg ((unit π).app V)
    change (KernelIdeal.sectionIdeal π V).toCotangent _ =
      (KernelIdeal.sectionIdeal π V).toCotangent
        ⟨O.obj.map i ((KernelIdeal.sectionsIso π U).hom x),
          PresheafOfModules.KernelCotangent.ideal_le_comap π.hom i
            ((KernelIdeal.sectionsIso π U).hom x).property⟩
    apply congrArg (KernelIdeal.sectionIdeal π V).toCotangent
    apply Subtype.ext
    calc
      _ = KernelIdeal.ιApp π V ((KernelIdeal.sheaf π).val.map i x) :=
        KernelIdeal.sectionsIso_hom_coe π V _
      _ = O.obj.map i (KernelIdeal.ιApp π U x) :=
        PresheafOfModules.naturality_apply (KernelIdeal.ι π).val i x
      _ = _ := congrArg (O.obj.map i) (KernelIdeal.sectionsIso_hom_coe π U x).symm
  · exact PresheafOfModules.naturality_apply (unit π) i _

/-- The explicit kernel-class map on sheaves. -/
def inverseGenerator : KernelIdeal.sheaf π ⟶ source π where
  val := { app := inverseGeneratorApp π, naturality := inverseGeneratorApp_naturality π }

/-- The kernel-class map annihilates the product image. -/
theorem inverseGenerator_condition :
    productInclusionRight (KernelIdeal.subobject π) (KernelIdeal.subobject π) ≫
      inverseGenerator π = 0 := by sorry

/-- The inverse comparison is explicit cokernel descent of the kernel-class map. -/
def comparisonInv :
    productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π) ⟶ source π :=
  cokernel.desc _ (inverseGenerator π) (inverseGenerator_condition π)

@[reassoc (attr := simp)]
theorem projection_comp_comparisonInv :
    productModuleProjection (KernelIdeal.subobject π) (KernelIdeal.subobject π) ≫
      comparisonInv π = inverseGenerator π := by
  apply cokernel.π_desc

/-- On a genuine kernel section the inverse returns precisely its conormal class. -/
theorem comparisonInv_generator (U : Cᵒᵖ) (x : KernelIdeal.sectionIdeal π U) :
    (comparisonInv π).val.app U (generator π U x) =
      (unit π).app U ((KernelIdeal.sectionIdeal π U).toCotangent x) := by
  have h := congrArg (fun k => k.val.app U ((KernelIdeal.sectionsIso π U).inv x))
    (projection_comp_comparisonInv π)
  change (comparisonInv π).val.app U (generator π U x) = (unit π).app U
    ((KernelIdeal.sectionIdeal π U).toCotangent
      ((KernelIdeal.sectionsIso π U).hom ((KernelIdeal.sectionsIso π U).inv x))) at h
  simpa only [Iso.inv_hom_id_apply] using h

/-- The forward comparison has its defining generator formula after sheafification. -/
theorem unit_comp_comparison : unit π ≫ (comparison π).val = comparisonPresheaf π := by
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf J O).obj)).homEquiv _ _).apply_symm_apply _

/-- Both explicit maps are inverse on the associated sectionwise conormal. -/
theorem comparison_comp_inv : comparison π ≫ comparisonInv π = 𝟙 (source π) := by
  apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf J O).obj)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  change unit π ≫ ((comparison π).val ≫ (comparisonInv π).val) = unit π ≫ 𝟙 _
  rw [← Category.assoc, unit_comp_comparison, Category.comp_id]
  ext U x
  obtain ⟨x, rfl⟩ := (KernelIdeal.sectionIdeal π U).toCotangent_surjective x
  exact comparisonInv_generator π U x

/-- Both explicit maps are inverse on the product-image quotient. -/
theorem inv_comp_comparison : comparisonInv π ≫ comparison π = 𝟙 _ := by
  apply (cancel_epi (productModuleProjection
    (KernelIdeal.subobject π) (KernelIdeal.subobject π))).mp
  rw [← Category.assoc, projection_comp_comparisonInv, Category.comp_id]
  apply SheafOfModules.hom_ext
  ext U x
  have h := congrArg (fun k => k.app U
    ((KernelIdeal.sectionIdeal π U).toCotangent ((KernelIdeal.sectionsIso π U).hom x)))
    (unit_comp_comparison π)
  change (comparison π).val.app U ((unit π).app U
    ((KernelIdeal.sectionIdeal π U).toCotangent ((KernelIdeal.sectionsIso π U).hom x))) =
      (productModuleProjection (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.app U
        ((KernelIdeal.sectionsIso π U).inv ((KernelIdeal.sectionsIso π U).hom x)) at h
  change (comparison π).val.app U ((unit π).app U
    ((KernelIdeal.sectionIdeal π U).toCotangent ((KernelIdeal.sectionsIso π U).hom x))) =
      (productModuleProjection (KernelIdeal.subobject π) (KernelIdeal.subobject π)).val.app U x
  simpa only [Iso.hom_inv_id_apply] using h

/-- Comparison with `I/I²`, with both directions specified by quotient eliminators. -/
def comparisonIso : source π ≅
    productModule (KernelIdeal.subobject π) (KernelIdeal.subobject π) where
  hom := comparison π
  inv := comparisonInv π
  hom_inv_id := comparison_comp_inv π
  inv_hom_id := inv_comp_comparison π

end KernelConormal

end ProductModule

/-- The map `O / P ⟶ O / Q` induced by an inclusion of ideal subobjects. Its data is the
sectionwise quotient eliminator and the sheafification lift. -/
def mapOfLE {P Q : Subobject (unitModule J O)} (h : P ≤ Q) :
    sheaf P ⟶ sheaf Q :=
  lift P (projection Q) (by simpa only [kernelIdealSubobject_projection] using h)

@[reassoc (attr := simp)]
theorem projection_comp_mapOfLE {P Q : Subobject (unitModule J O)} (h : P ≤ Q) :
    projection P ≫ mapOfLE h = projection Q :=
  projection_comp_lift P (projection Q) _

theorem mapOfLE_unique {P Q : Subobject (unitModule J O)} (h : P ≤ Q)
    (f : sheaf P ⟶ sheaf Q) (hf : projection P ≫ f = projection Q) :
    f = mapOfLE h :=
  lift_unique P (projection Q) _ f hf

@[simp]
theorem mapOfLE_refl (P : Subobject (unitModule J O)) :
    mapOfLE (le_refl P) = 𝟙 (sheaf P) := by
  symm
  apply mapOfLE_unique
  simp

@[reassoc (attr := simp)]
theorem mapOfLE_comp {P Q R : Subobject (unitModule J O)} (h : P ≤ Q) (k : Q ≤ R) :
    mapOfLE h ≫ mapOfLE k = mapOfLE (h.trans k) := by
  apply mapOfLE_unique
  simp

/-- The canonical map `O / (IK) ⟶ O / I` anchored to the actual product image. -/
def productToLeft
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    (I K : Subobject (unitModule J O)) : sheaf (product I K) ⟶ sheaf I :=
  mapOfLE (product_le_left I K)

@[reassoc (attr := simp)]
theorem projection_comp_productToLeft
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    (I K : Subobject (unitModule J O)) :
    projection (product I K) ≫ productToLeft I K = projection I :=
  projection_comp_mapOfLE _

/-- Naturality of the product-to-factor quotient map in both ideal inclusions. -/
@[reassoc]
theorem productToLeft_naturality
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    {I I' K K' : Subobject (unitModule J O)} (hI : I ≤ I') (hK : K ≤ K') :
    mapOfLE (product_mono hI hK) ≫ productToLeft I' K' =
      productToLeft I K ≫ mapOfLE hI := by
  simp [productToLeft]

/-- The quotient lift associated to the actual product image satisfies the projection square.
The containment proof is an explicit argument, so the induced map is the canonical `lift`. -/
@[reassoc (attr := simp)]
theorem productLift_spec
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    (I K : Subobject (unitModule J O))
    (h : product I K ≤ KernelIdeal.subobject (projection I)) :
    projection (product I K) ≫
        lift (product I K) (projection I) h = projection I := by
  exact projection_comp_lift (product I K) (projection I) h

/-- The quotient ring sheaf `O / I`, after forgetting commutativity. -/
noncomputable abbrev ringSheaf
    (I : Subobject (unitModule J O)) : Sheaf J RingCat.{w} :=
  SheafOfModules.RingedSite.ringSheaf J (sheaf I)

/-- The quotient projection after forgetting commutativity. -/
noncomputable abbrev ringProjection
    (I : Subobject (unitModule J O)) :
    SheafOfModules.RingedSite.ringSheaf J O ⟶ ringSheaf I :=
  SheafOfModules.RingedSite.ringSheafMap (projection I)

end QuotientSheaf

end IdealSheaf.Quotient

namespace IdealSheaf.PowerQuotient

/-- Restriction maps preserve every sectionwise ideal power. -/
theorem sections_le_comap
    (I : Subobject (unitModule J O)) {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℕ) :
    IdealSheaf.sections I U ^ n ≤
      (IdealSheaf.sections I V ^ n).comap (O.obj.map f).hom := sorry

/-- The section object of the quotient presheaf `O / I ^ n`. -/
noncomputable abbrev sections
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (O.obj.obj U ⧸ IdealSheaf.sections I U ^ n)

/-- The restriction map on the sectionwise quotient presheaf `O / I ^ n`. -/
noncomputable def restriction
    (I : Subobject (unitModule J O)) (n : ℕ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sections I n U ⟶ sections I n V :=
  CommRingCat.ofHom <|
    Ideal.quotientMap (IdealSheaf.sections I V ^ n) (O.obj.map f).hom
      (sections_le_comap I f n)

/-- Identity restrictions act identically on quotients by an ideal power. -/
theorem restriction_id
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) :
    restriction I n (𝟙 U) =
      𝟙 (sections I n U) := sorry

/-- Composite restrictions act by the composite map on quotients by an ideal power. -/
theorem restriction_comp
    (I : Subobject (unitModule J O)) (n : ℕ) {U V W : Cᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) :
    restriction I n (f ≫ g) =
      restriction I n f ≫
        restriction I n g := sorry

/-- The presheaf of sectionwise quotients `O(U) / I(U) ^ n`. -/
noncomputable def presheaf
    (I : Subobject (unitModule J O)) (n : ℕ) : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := sections I n U
  map f := restriction I n f
  map_id U := restriction_id I n U
  map_comp f g := restriction_comp I n f g

/-- The quotient-by-`I ^ n` projection on one object of the site. -/
noncomputable def sectionProjection
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) :
    O.obj.obj U ⟶ sections I n U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

/-- The quotient-by-`I ^ n` projections commute with restrictions. -/
theorem sectionProjection_naturality
    (I : Subobject (unitModule J O)) (n : ℕ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    O.obj.map f ≫ sectionProjection I n V =
      sectionProjection I n U ≫
        restriction I n f := sorry

/-- The presheaf-level quotient projection `O ⟶ O / I ^ n`. -/
noncomputable def presheafProjection
    (I : Subobject (unitModule J O)) (n : ℕ) :
    O.obj ⟶ presheaf I n where
  app U := sectionProjection I n U
  naturality {_ _} f :=
    sectionProjection_naturality I n f

section Sheafification

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The quotient sheaf of commutative rings `O / I ^ n`. -/
noncomputable abbrev sheaf
    (I : Subobject (unitModule J O)) (n : ℕ) : Sheaf J CommRingCat.{w} :=
  PresheafOfModules.commRingSheafification J (presheaf I n)

/-- The canonical quotient projection `O ⟶ O / I ^ n`. -/
noncomputable def projection
    (I : Subobject (unitModule J O)) (n : ℕ) :
    O ⟶ sheaf I n :=
  { hom := presheafProjection I n ≫
      CategoryTheory.toSheafify J (presheaf I n) }

/-- The quotient ring sheaf `O / I ^ n`, after forgetting commutativity. -/
noncomputable abbrev ringSheaf
    (I : Subobject (unitModule J O)) (n : ℕ) : Sheaf J RingCat.{w} :=
  SheafOfModules.RingedSite.ringSheaf J (sheaf I n)

/-- The projection `O ⟶ O / I ^ n` after forgetting commutativity. -/
noncomputable abbrev ringProjection
    (I : Subobject (unitModule J O)) (n : ℕ) :
    SheafOfModules.RingedSite.ringSheaf J O ⟶ ringSheaf I n :=
  SheafOfModules.RingedSite.ringSheafMap (projection I n)

end Sheafification

/-- The canonical section map `O(U) / I(U) ^ m ⟶ O(U) / I(U) ^ n` associated to an
inequality `n ≤ m`. -/
noncomputable def sectionMap
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) (U : Cᵒᵖ) :
    sections I m U ⟶ sections I n U :=
  CommRingCat.ofHom (Ideal.Quotient.factorPow (IdealSheaf.sections I U) h)

/-- The maps between sectionwise ideal-power quotients commute with restriction maps. -/
theorem sectionMap_naturality
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    restriction I m f ≫ sectionMap I h V =
      sectionMap I h U ≫ restriction I n f := sorry

/-- The presheaf map `O / I ^ m ⟶ O / I ^ n` associated to `n ≤ m`. -/
noncomputable def presheafMap
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) :
    presheaf I m ⟶
      presheaf I n where
  app U := sectionMap I h U
  naturality {_ _} f := sectionMap_naturality I h f

/-- The quotient projection to `O / I ^ m`, followed by the presheaf map associated to
`n ≤ m`, is the quotient projection to `O / I ^ n`. -/
theorem presheafProjection_comp_map
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) :
    presheafProjection I m ≫ presheafMap I h =
      presheafProjection I n := sorry

/-- The one-step section map `O(U) / I(U) ^ (n + 1) ⟶ O(U) / I(U) ^ n`. -/
noncomputable abbrev sectionTransition
    (I : Subobject (unitModule J O)) (n : ℕ) (U : Cᵒᵖ) :
    sections I (n + 1) U ⟶ sections I n U :=
  sectionMap I n.le_succ U

/-- The one-step presheaf transition `O / I ^ (n + 1) ⟶ O / I ^ n`. -/
noncomputable abbrev presheafTransition
    (I : Subobject (unitModule J O)) (n : ℕ) :
    presheaf I (n + 1) ⟶
      presheaf I n :=
  presheafMap I n.le_succ

/-- The inverse system of presheaves `n ↦ O / I ^ n`. -/
noncomputable abbrev presheafSystem
    (I : Subobject (unitModule J O)) :
    ℕᵒᵖ ⥤ (Cᵒᵖ ⥤ CommRingCat.{w}) :=
  Functor.ofOpSequence (presheafTransition I)

section Sheaf

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The sheaf map `O / I ^ m ⟶ O / I ^ n` associated to `n ≤ m`. -/
noncomputable abbrev sheafMap
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) :
    sheaf I m ⟶
      sheaf I n :=
  PresheafOfModules.commRingSheafificationMap J (presheafMap I h)

/-- The quotient projection to `O / I ^ m`, followed by the sheaf map associated to
`n ≤ m`, is the quotient projection to `O / I ^ n`. -/
theorem sheafProjection_comp_map
    (I : Subobject (unitModule J O)) {m n : ℕ} (h : n ≤ m) :
    projection I m ≫ sheafMap I h =
      projection I n := sorry

/-- The one-step sheaf transition `O / I ^ (n + 1) ⟶ O / I ^ n`. -/
@[stacks 0631 "ideal-power quotient transition"]
noncomputable abbrev sheafTransition
    (I : Subobject (unitModule J O)) (n : ℕ) :
    sheaf I (n + 1) ⟶
      sheaf I n :=
  sheafMap I n.le_succ

/-- The inverse system of sheaves `n ↦ O / I ^ n`. -/
noncomputable abbrev sheafSystem
    (I : Subobject (unitModule J O)) :
    ℕᵒᵖ ⥤ Sheaf J CommRingCat.{w} :=
  Functor.ofOpSequence (sheafTransition I)

/-- The `n`th graded piece of the ideal-power filtration, represented intrinsically as the
kernel ideal sheaf of `O / I ^ (n + 1) ⟶ O / I ^ n`. -/
@[stacks 0631 "graded piece"]
noncomputable abbrev gradedPiece
    (I : Subobject (unitModule J O)) (n : ℕ) :
    SheafOfModules (SheafOfModules.RingedSite.ringSheaf J (sheaf I (n + 1))) :=
  KernelIdeal.sheaf (sheafTransition I n)

end Sheaf

end IdealSheaf.PowerQuotient

namespace IdealSheaf.TargetQuotient

/-- The image of `I(U)` in the target section ring under a map `O ⟶ O'`. -/
noncomputable def ideal
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    Ideal (O'.obj.obj U) :=
  Ideal.map (alpha.hom.app U).hom (IdealSheaf.sections I U)

/-- Target restrictions preserve the extended ideals of sections. -/
theorem ideal_le_comap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    ideal alpha I U ≤
      (ideal alpha I V).comap (O'.obj.map f).hom := sorry

/-- The section object of `O' / I O'`. -/
noncomputable abbrev sections
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    CommRingCat.{w} :=
  CommRingCat.of (O'.obj.obj U ⧸ ideal alpha I U)

/-- The restriction map on the sectionwise target quotient `O' / I O'`. -/
noncomputable def restriction
    (alpha : O ⟶ O') (I : Subobject (unitModule J O))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    sections alpha I U ⟶ sections alpha I V :=
  CommRingCat.ofHom <|
    Ideal.quotientMap (ideal alpha I V) (O'.obj.map f).hom
      (ideal_le_comap alpha I f)

/-- Identity restrictions act identically on target quotient sections. -/
theorem restriction_id
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    restriction alpha I (𝟙 U) =
      𝟙 (sections alpha I U) := sorry

/-- Composite restrictions act by the composite map on target quotient sections. -/
theorem restriction_comp
    (alpha : O ⟶ O') (I : Subobject (unitModule J O))
    {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    restriction alpha I (f ≫ g) =
      restriction alpha I f ≫
        restriction alpha I g := sorry

/-- The presheaf of sectionwise target quotients `O'(U) / I(U) O'(U)`. -/
noncomputable def presheaf
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := sections alpha I U
  map f := restriction alpha I f
  map_id U := restriction_id alpha I U
  map_comp f g := restriction_comp alpha I f g

/-- The quotient projection onto a target quotient section. -/
noncomputable def sectionProjection
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    O'.obj.obj U ⟶ sections alpha I U :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

/-- Target quotient projections commute with restrictions. -/
theorem sectionProjection_naturality
    (alpha : O ⟶ O') (I : Subobject (unitModule J O))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    O'.obj.map f ≫ sectionProjection alpha I V =
      sectionProjection alpha I U ≫
        restriction alpha I f := sorry

/-- The presheaf-level projection `O' ⟶ O' / I O'`. -/
noncomputable def presheafProjection
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    O'.obj ⟶ presheaf alpha I where
  app U := sectionProjection alpha I U
  naturality {_ _} f :=
    sectionProjection_naturality alpha I f

section TargetQuotientSheaf

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The target quotient sheaf `O' / I O'`. -/
noncomputable abbrev sheaf
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    Sheaf J CommRingCat.{w} :=
  PresheafOfModules.commRingSheafification J
    (presheaf alpha I)

/-- The canonical target quotient projection `O' ⟶ O' / I O'`. -/
noncomputable def projection
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    O' ⟶ sheaf alpha I :=
  { hom := presheafProjection alpha I ≫
      CategoryTheory.toSheafify J (presheaf alpha I) }

/-- The target quotient ring sheaf after forgetting commutativity. -/
noncomputable abbrev ringSheaf
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    Sheaf J RingCat.{w} :=
  SheafOfModules.RingedSite.ringSheaf J (sheaf alpha I)

/-- The target quotient projection after forgetting commutativity. -/
noncomputable abbrev ringProjection
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    SheafOfModules.RingedSite.ringSheaf J O' ⟶ ringSheaf alpha I :=
  SheafOfModules.RingedSite.ringSheafMap (projection alpha I)

end TargetQuotientSheaf

/-- The map from a source quotient section to the corresponding target quotient section. -/
noncomputable def sectionMap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) (U : Cᵒᵖ) :
    IdealSheaf.Quotient.sections I U ⟶ sections alpha I U :=
  CommRingCat.ofHom <|
    Ideal.quotientMap (ideal alpha I U) (alpha.hom.app U).hom
      Ideal.le_comap_map

/-- The quotient maps induced by `alpha` commute with restrictions. -/
theorem sectionMap_naturality
    (alpha : O ⟶ O') (I : Subobject (unitModule J O))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    IdealSheaf.Quotient.restriction I f ≫ sectionMap alpha I V =
      sectionMap alpha I U ≫
        restriction alpha I f := sorry

/-- The presheaf map `O / I ⟶ O' / I O'` induced by `alpha`. -/
noncomputable def presheafMap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    IdealSheaf.Quotient.presheaf I ⟶ presheaf alpha I where
  app U := sectionMap alpha I U
  naturality {_ _} f := sectionMap_naturality alpha I f

/-- The quotient projections and the induced presheaf map form the canonical square. -/
theorem presheafProjection_comp_map
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    IdealSheaf.Quotient.presheafProjection I ≫ presheafMap alpha I =
      alpha.hom ≫ presheafProjection alpha I := sorry

section QuotientSheafMap

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The quotient sheaf map `O / I ⟶ O' / I O'` induced by `alpha`. -/
noncomputable abbrev sheafMap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    IdealSheaf.Quotient.sheaf I ⟶ sheaf alpha I :=
  PresheafOfModules.commRingSheafificationMap J
    (presheafMap alpha I)

/-- The quotient sheaf map after forgetting commutativity. -/
@[stacks 0GLY "quotient map"]
noncomputable abbrev ringMap
    (alpha : O ⟶ O') (I : Subobject (unitModule J O)) :
    IdealSheaf.Quotient.ringSheaf I ⟶ ringSheaf alpha I :=
  SheafOfModules.RingedSite.ringSheafMap (sheafMap alpha I)

end QuotientSheafMap

end IdealSheaf.TargetQuotient

end SheafOfModules.RingedSite
