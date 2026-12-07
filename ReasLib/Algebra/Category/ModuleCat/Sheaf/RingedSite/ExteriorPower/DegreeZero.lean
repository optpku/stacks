module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction

/-!
# Zeroth exterior powers of module sheaves

The objectwise zeroth-exterior-power isomorphism is transported through module sheafification.
Its inverse is the existing exterior unit, so downstream constructions can use either the
isomorphism or the multiplication API without a comparison choice.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.ExteriorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The zeroth exterior-power sheaf is canonically the structure module. -/
@[stacks 01CF "zeroth exterior power of module sheaves"]
noncomputable def degreeZeroIso (F : ringedSiteModuleCategory J O) :
    sheaf O F 0 ≅ unitModule J O :=
  (moduleSheafification O).mapIso
      (PresheafOfModules.ExteriorPower.degreeZeroIso O.obj F.val) ≪≫
    moduleSheafificationValIso O (unitModule J O)

/-- The canonical projection from the zeroth exterior-power sheaf to the structure module. -/
noncomputable def degreeZero (F : ringedSiteModuleCategory J O) :
    sheaf O F 0 ⟶ unitModule J O :=
  (degreeZeroIso O F).hom

/-- The forward map of the zeroth-exterior-power isomorphism is `degreeZero`. -/
@[simp]
theorem degreeZeroIso_hom (F : ringedSiteModuleCategory J O) :
    (degreeZeroIso O F).hom = degreeZero O F := rfl

/-- The inverse zeroth-exterior-power isomorphism is the exterior unit. -/
@[simp]
theorem degreeZeroIso_inv (F : ringedSiteModuleCategory J O) :
    (degreeZeroIso O F).inv = one O F := by
  change (moduleSheafificationValIso O (unitModule J O)).inv ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.degreeZeroIso O.obj F.val).inv =
    (moduleSheafificationValIso O (unitModule J O)).inv ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.oneHom O.obj F.val)
  rw [PresheafOfModules.ExteriorPower.degreeZeroIso_inv]

/-- The degree-zero exterior unit is canonically an isomorphism. -/
instance one_isIso (F : ringedSiteModuleCategory J O) :
    IsIso (one O F) := by
  rw [← degreeZeroIso_inv O F]
  infer_instance

/-- Zeroth exterior-power projections are natural in the module sheaf. -/
@[reassoc]
theorem degreeZero_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    map O f 0 ≫ degreeZero O G = degreeZero O F := by
  change (moduleSheafification O).map
      (PresheafOfModules.ExteriorPower.hom O.obj f.val 0) ≫
        ((moduleSheafification O).map
          (PresheafOfModules.ExteriorPower.degreeZero O.obj G.val) ≫
            (moduleSheafificationValIso O (unitModule J O)).hom) =
    (moduleSheafification O).map
      (PresheafOfModules.ExteriorPower.degreeZero O.obj F.val) ≫
        (moduleSheafificationValIso O (unitModule J O)).hom
  rw [← Category.assoc, ← Functor.map_comp]
  rw (config := { transparency := .all })
    [PresheafOfModules.ExteriorPower.degreeZero_naturality]

/-- Naturality of the zeroth-exterior-power identification. -/
@[stacks 01CF "zeroth exterior power identification naturality for module sheaves"]
theorem degreeZeroIso_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    (functor O 0).map f ≫ (degreeZeroIso O G).hom =
      (degreeZeroIso O F).hom ≫
        ((Functor.const _).obj (unitModule J O)).map f := by
  change map O f 0 ≫ degreeZero O G = degreeZero O F ≫ 𝟙 _
  rw [Category.comp_id]
  exact degreeZero_naturality O f

/-- Naturality of the inverse zeroth-exterior-power identification. -/
@[stacks 01CF "inverse zeroth exterior power identification naturality for module sheaves"]
theorem degreeZeroIso_inv_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    ((Functor.const _).obj (unitModule J O)).map f ≫
        (degreeZeroIso O G).inv =
      (degreeZeroIso O F).inv ≫ (functor O 0).map f := by
  change 𝟙 _ ≫ (degreeZeroIso O G).inv = (degreeZeroIso O F).inv ≫ map O f 0
  rw [Category.id_comp]
  apply (cancel_mono (degreeZeroIso O G).hom).1
  rw [Category.assoc]
  change (degreeZeroIso O G).inv ≫ (degreeZeroIso O G).hom =
    (degreeZeroIso O F).inv ≫ (map O f 0 ≫ degreeZero O G)
  rw [degreeZero_naturality]
  exact (degreeZeroIso O G).inv_hom_id.trans (degreeZeroIso O F).inv_hom_id.symm

/-- The degree-zero exterior-power maps form the forward natural transformation to the
structure module. -/
@[stacks 01CF "forward zeroth exterior power natural transformation for module sheaves"]
noncomputable def degreeZeroNatTrans :
    functor O 0 ⟶ (Functor.const _).obj (unitModule J O) where
  app F := (degreeZeroIso O F).hom
  naturality _ _ f := degreeZeroIso_naturality O f

/-- The inverse components of the degree-zero exterior-power identifications form the inverse
natural transformation. -/
@[stacks 01CF "inverse zeroth exterior power natural transformation for module sheaves"]
noncomputable def degreeZeroInvNatTrans :
    (Functor.const _).obj (unitModule J O) ⟶ functor O 0 where
  app F := (degreeZeroIso O F).inv
  naturality _ _ f := degreeZeroIso_inv_naturality O f

/-- A component of the forward degree-zero natural transformation is `degreeZero`. -/
@[simp, stacks 01CF "forward zeroth exterior power natural transformation component"]
theorem degreeZeroNatTrans_app (F : ringedSiteModuleCategory J O) :
    (degreeZeroNatTrans O).app F = degreeZero O F := rfl

/-- A component of the inverse degree-zero natural transformation is the exterior unit. -/
@[simp, stacks 01CF "inverse zeroth exterior power natural transformation component"]
theorem degreeZeroInvNatTrans_app (F : ringedSiteModuleCategory J O) :
    (degreeZeroInvNatTrans O).app F = (degreeZeroIso O F).inv := rfl

/-- The forward degree-zero natural transformation followed by its inverse is the identity. -/
@[simp, stacks 01CF "zeroth exterior power natural transformation forward-inverse law"]
theorem degreeZeroNatTrans_hom_inv_id :
    degreeZeroNatTrans O ≫ degreeZeroInvNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (degreeZeroIso O F).hom_inv_id

/-- The inverse degree-zero natural transformation followed by its forward map is the identity. -/
@[simp, stacks 01CF "zeroth exterior power natural transformation inverse-forward law"]
theorem degreeZeroNatTrans_inv_hom_id :
    degreeZeroInvNatTrans O ≫ degreeZeroNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (degreeZeroIso O F).inv_hom_id

/-- Zeroth exterior powers are naturally the constant structure-module functor. -/
@[stacks 01CF "natural zeroth exterior power of module sheaves"]
noncomputable def degreeZeroNatIso :
    functor O 0 ≅ (Functor.const _).obj (unitModule J O) :=
  { hom := degreeZeroNatTrans O
    inv := degreeZeroInvNatTrans O
    hom_inv_id := degreeZeroNatTrans_hom_inv_id O
    inv_hom_id := degreeZeroNatTrans_inv_hom_id O }

/-- The forward natural transformation of `degreeZeroNatIso` is explicit. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism hom"]
theorem degreeZeroNatIso_hom :
    (degreeZeroNatIso O).hom = degreeZeroNatTrans O := rfl

/-- The inverse natural transformation of `degreeZeroNatIso` is explicit. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism inverse"]
theorem degreeZeroNatIso_inv :
    (degreeZeroNatIso O).inv = degreeZeroInvNatTrans O := rfl

/-- A component of `degreeZeroNatIso` is the objectwise zeroth-exterior-power isomorphism. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism component"]
theorem degreeZeroNatIso_app (F : ringedSiteModuleCategory J O) :
    (degreeZeroNatIso O).app F = degreeZeroIso O F := by
  apply Iso.ext
  rfl

/-- The forward component of `degreeZeroNatIso` is `degreeZero`. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism hom component"]
theorem degreeZeroNatIso_hom_app (F : ringedSiteModuleCategory J O) :
    (degreeZeroNatIso O).hom.app F = degreeZero O F := rfl

/-- The inverse component of `degreeZeroNatIso` is the exterior unit. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism inverse component"]
theorem degreeZeroNatIso_inv_app (F : ringedSiteModuleCategory J O) :
    (degreeZeroNatIso O).inv.app F = (degreeZeroIso O F).inv := rfl

end SheafOfModules.RingedSite.ExteriorPower

