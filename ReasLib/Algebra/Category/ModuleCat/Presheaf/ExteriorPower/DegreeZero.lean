module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Multiplication

/-!
# Zeroth exterior powers of module presheaves

Mathlib's canonical isomorphism `ModuleCat.exteriorPower.iso₀` is compatible with restriction of
scalars and therefore assembles into an isomorphism from the zeroth exterior-power presheaf to the
tensor-unit presheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorPower

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The objectwise zeroth-exterior-power isomorphisms commute with restriction maps. -/
theorem degreeZeroIso_app_naturality
    (F : PresheafOfModules.{w} (RingPresheaf O)) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (presheaf O F 0).map f ≫
        (ModuleCat.restrictScalars ((RingPresheaf O).map f).hom).map
          (ModuleCat.exteriorPower.iso₀ (sectionObj O F V)).hom =
      (ModuleCat.exteriorPower.iso₀ (sectionObj O F U)).hom ≫
        (𝟙_ (PresheafOfModules.{w} (RingPresheaf O))).map f := by
  apply ModuleCat.exteriorPower.hom_ext
  apply ModuleCat.AlternatingMap.ext
  intro x
  change (ModuleCat.exteriorPower.iso₀ (sectionObj O F V)).hom
      (map O F 0 f (ModuleCat.exteriorPower.mk x)) =
    (PresheafOfModules.unit (RingPresheaf O)).map f
      ((ModuleCat.exteriorPower.iso₀ (sectionObj O F U)).hom
        (ModuleCat.exteriorPower.mk x))
  have hmap : map O F 0 f (ModuleCat.exteriorPower.mk x) =
      ModuleCat.exteriorPower.mk (R := O.obj V) (M := sectionObj O F V)
        (fun j ↦ restriction O F f (x j)) := by
    -- Pin the algebra to the same ring map used by `mapRestrictScalars`.
    letI : Algebra (O.obj U) (O.obj V) := (O.map f).hom.toAlgebra
    -- Use the target object's own action and its restriction along that algebra map.
    letI : Module (O.obj V) ((sectionObj O F V).exteriorPower 0) :=
      ((sectionObj O F V).exteriorPower 0).isModule
    letI targetModule : Module (O.obj U)
        (_root_.RestrictScalars (O.obj U) (O.obj V)
          ((sectionObj O F V).exteriorPower 0)) :=
      _root_.RestrictScalars.module _ _ _
    exact @_root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (O.obj U) _ 0 (sectionObj O F U)
      (_root_.RestrictScalars (O.obj U) (O.obj V)
        ((sectionObj O F V).exteriorPower 0)) _ _ _ targetModule _ x
  rw [hmap, ModuleCat.exteriorPower.iso₀_hom_apply,
    ModuleCat.exteriorPower.iso₀_hom_apply]
  change (1 : O.obj V) = (O.map f).hom (1 : O.obj U)
  exact (O.map f).hom.map_one.symm

/-- The zeroth exterior-power presheaf is canonically the tensor-unit presheaf. -/
@[stacks 01CF "zeroth exterior power of module presheaves"]
noncomputable def degreeZeroIso
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    presheaf O F 0 ≅ 𝟙_ (PresheafOfModules.{w} (RingPresheaf O)) :=
  PresheafOfModules.isoMk
    (fun U ↦ ModuleCat.exteriorPower.iso₀ (sectionObj O F U))
    (fun _ _ f ↦ degreeZeroIso_app_naturality O F f)

/-- The canonical projection from the zeroth exterior-power presheaf to the tensor unit. -/
noncomputable def degreeZero
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    presheaf O F 0 ⟶ 𝟙_ (PresheafOfModules.{w} (RingPresheaf O)) :=
  (degreeZeroIso O F).hom

/-- The forward map of the zeroth-exterior-power isomorphism is `degreeZero`. -/
@[simp, stacks 01CF "zeroth exterior power forward map"]
theorem degreeZeroIso_hom
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroIso O F).hom = degreeZero O F := rfl

/-- The inverse zeroth-exterior-power isomorphism is the exterior unit. -/
@[simp, stacks 01CF "zeroth exterior power inverse map"]
theorem degreeZeroIso_inv
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroIso O F).inv = oneHom O F := by
  apply PresheafOfModules.hom_ext
  intro U
  rfl

/-- The degree-zero exterior unit is canonically an isomorphism. -/
instance oneHom_isIso
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    IsIso (oneHom O F) := by
  rw [← degreeZeroIso_inv O F]
  infer_instance

/-- Zeroth exterior-power projections are natural in the module presheaf. -/
@[reassoc]
theorem degreeZero_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) :
    hom O f 0 ≫ degreeZero O G = degreeZero O F := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.exteriorPower.iso₀_hom_naturality (homApp O f U)

/-- Naturality of the zeroth-exterior-power identification. -/
@[stacks 01CF "zeroth exterior power identification naturality"]
theorem degreeZeroIso_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) :
    (functor O 0).map f ≫ (degreeZeroIso O G).hom =
      (degreeZeroIso O F).hom ≫
        ((Functor.const _).obj
          (𝟙_ (PresheafOfModules.{w} (RingPresheaf O)))).map f := by
  change hom O f 0 ≫ degreeZero O G = degreeZero O F ≫ 𝟙 _
  rw [Category.comp_id]
  exact degreeZero_naturality O f

/-- Naturality of the inverse zeroth-exterior-power identification. -/
@[stacks 01CF "inverse zeroth exterior power identification naturality"]
theorem degreeZeroIso_inv_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) :
    ((Functor.const _).obj
          (𝟙_ (PresheafOfModules.{w} (RingPresheaf O)))).map f ≫
        (degreeZeroIso O G).inv =
      (degreeZeroIso O F).inv ≫ (functor O 0).map f := by
  change 𝟙 _ ≫ (degreeZeroIso O G).inv = (degreeZeroIso O F).inv ≫ hom O f 0
  rw [Category.id_comp]
  apply (cancel_mono (degreeZeroIso O G).hom).1
  rw [Category.assoc]
  change (degreeZeroIso O G).inv ≫ (degreeZeroIso O G).hom =
    (degreeZeroIso O F).inv ≫ (hom O f 0 ≫ degreeZero O G)
  rw [degreeZero_naturality]
  exact (degreeZeroIso O G).inv_hom_id.trans (degreeZeroIso O F).inv_hom_id.symm

/-- The degree-zero exterior-power maps form the forward natural transformation to the tensor
unit. -/
@[stacks 01CF "forward zeroth exterior power natural transformation"]
noncomputable def degreeZeroNatTrans :
    functor O 0 ⟶
      (Functor.const _).obj (𝟙_ (PresheafOfModules.{w} (RingPresheaf O))) where
  app F := (degreeZeroIso O F).hom
  naturality _ _ f := degreeZeroIso_naturality O f

/-- The inverse components of the degree-zero exterior-power identifications form the inverse
natural transformation. -/
@[stacks 01CF "inverse zeroth exterior power natural transformation"]
noncomputable def degreeZeroInvNatTrans :
    (Functor.const _).obj (𝟙_ (PresheafOfModules.{w} (RingPresheaf O))) ⟶
      functor O 0 where
  app F := (degreeZeroIso O F).inv
  naturality _ _ f := degreeZeroIso_inv_naturality O f

/-- A component of the forward degree-zero natural transformation is `degreeZero`. -/
@[simp, stacks 01CF "forward zeroth exterior power natural transformation component"]
theorem degreeZeroNatTrans_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroNatTrans O).app F = degreeZero O F := rfl

/-- A component of the inverse degree-zero natural transformation is the exterior unit. -/
@[simp, stacks 01CF "inverse zeroth exterior power natural transformation component"]
theorem degreeZeroInvNatTrans_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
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

/-- Zeroth exterior powers are naturally the constant tensor-unit presheaf. -/
@[stacks 01CF "natural zeroth exterior power of module presheaves"]
noncomputable def degreeZeroNatIso :
    functor O 0 ≅
      (Functor.const _).obj (𝟙_ (PresheafOfModules.{w} (RingPresheaf O))) :=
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
theorem degreeZeroNatIso_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroNatIso O).app F = degreeZeroIso O F := by
  apply Iso.ext
  rfl

/-- The forward component of `degreeZeroNatIso` is `degreeZero`. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism hom component"]
theorem degreeZeroNatIso_hom_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroNatIso O).hom.app F = degreeZero O F := rfl

/-- The inverse component of `degreeZeroNatIso` is the exterior unit. -/
@[simp, stacks 01CF "zeroth exterior power natural isomorphism inverse component"]
theorem degreeZeroNatIso_inv_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (degreeZeroNatIso O).inv.app F = (degreeZeroIso O F).inv := rfl

end PresheafOfModules.ExteriorPower

