module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.CategoryTheory.Adjunction.ReflectiveColimits

/-!
# Exactness properties of tensor products of module sheaves

This leaf records categorical infrastructure of the canonical tensor product on modules over a
commutative ring sheaf.  It is deliberately independent of flatness: additivity and right
exactness belong to tensor itself and should be reusable by every later homological development.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w w' v'

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

private theorem tensorRight_preservesColimitsOfShape
    {K : Type*} [Category K] [Small.{w} K]
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfShape K (tensorRight G) := by
  let L := PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)
  let R := SheafOfModules.forget (ringSheaf J O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)
  let S := tensorRight (R.obj G)
  letI : PreservesColimitsOfShape K (tensorLeft (R.obj G)) :=
    ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
      (fun U ↦ isColimitOfPreserves
        (tensorLeft (show ModuleCat (O.obj.obj U) from (R.obj G).obj U))
        (isColimitOfPreserves (PresheafOfModules.evaluation _ U) hc))⟩⟩⟩
  letI : PreservesColimitsOfShape K S :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (R.obj G))
  let comparison : S ⋙ L ≅ L ⋙ tensorRight G :=
    (Functor.Monoidal.commTensorRight L _).symm ≪≫
      Functor.isoWhiskerLeft L ((tensoringRight _).mapIso
        ((asIso adj.counit).app G))
  exact ⟨⟨fun hc ↦ ⟨adj.reflectiveMapColimitWitness (asIso adj.counit)
    S (tensorRight G) comparison (fun h ↦ isColimitOfPreserves S h) hc⟩⟩⟩

/-- The tensor product of modules over a commutative ring sheaf is additive in both variables. -/
@[stacks 03EP "additive tensor product on module sheaves"]
instance monoidalPreadditive :
    MonoidalPreadditive (ringedSiteModuleCategory.{u, v, w, w} J O) := by
  have hright (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
      (tensorRight G).Additive := by
    letI : PreservesFiniteColimits (tensorRight G) :=
      ⟨fun _ _ _ ↦ tensorRight_preservesColimitsOfShape G⟩
    letI : HasBinaryBiproducts (ringedSiteModuleCategory.{u, v, w, w} J O) :=
      HasBinaryBiproducts.of_hasBinaryProducts
    exact rightExactFunctor_le_additiveFunctor _ _ _
      (show PreservesFiniteColimits (tensorRight G) from inferInstance)
  have hleft (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
      (tensorLeft G).Additive := by
    letI := hright G
    exact Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight G).symm
  letI := hright
  letI := hleft
  exact ⟨fun {X Y Z} ↦ (tensorLeft X).map_zero Y Z,
    fun {X Y Z} ↦ (tensorRight X).map_zero Y Z,
    fun {_ _ _} _ _ ↦ (tensorLeft _).map_add,
    fun {_ _ _} _ _ ↦ (tensorRight _).map_add⟩

namespace ModuleOver

/-- The direct `over` presentation of modules on `C / U` inherits the canonical additive
tensor product.  This is the preadditive counterpart of `ModuleOver.monoidalCategory`. -/
@[stacks 03EP "additive tensor product on a slice site", instance]
theorem monoidalPreadditive (O : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    MonoidalPreadditive (SheafOfModules.{w} ((ringSheaf J O).over U)) :=
  SheafOfModules.RingedSite.monoidalPreadditive (J := J.over U) (O := O.over U)

end ModuleOver

/-- Tensoring module sheaves on the right preserves finite colimits. -/
@[stacks 03EP "right tensor preserves finite colimits"]
instance tensorRightPreservesFiniteColimits
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesFiniteColimits (tensorRight G) :=
  ⟨fun _ _ _ ↦ tensorRight_preservesColimitsOfShape G⟩

/-- Tensoring module sheaves on the right preserves binary biproducts. -/
instance tensorRightPreservesBinaryBiproducts
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesBinaryBiproducts (tensorRight G) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- Tensoring module sheaves on the left preserves colimits of shapes with `w`-small object types.
The size bound ensures that the underlying module-presheaf colimits exist pointwise; no size
bound on the base site or on the morphisms of the diagram shape is required. -/
@[stacks 03EP "left tensor preserves shaped colimits", instance]
theorem tensorLeftPreservesColimitsOfShape
    {K : Type*} [Category K] [Small.{w} K]
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfShape K (tensorLeft G) := by
  letI := tensorRight_preservesColimitsOfShape (K := K) G
  exact preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight G).symm

/-- Tensoring module sheaves on the right preserves colimits of shapes with `w`-small object types. -/
@[stacks 03EP "right tensor preserves shaped colimits", instance]
theorem tensorRightPreservesColimitsOfShape
    {K : Type*} [Category K] [Small.{w} K]
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfShape K (tensorRight G) :=
  tensorRight_preservesColimitsOfShape G

/-- Tensoring module sheaves on the left preserves colimits whose object universe is at most `w`. -/
@[stacks 03EP "left tensor preserves sized colimits", instance]
theorem tensorLeftPreservesColimitsOfSize
    [UnivLE.{w', w}]
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfSize.{v', w'} (tensorLeft G) where
  preservesColimitsOfShape := tensorLeftPreservesColimitsOfShape G

/-- Tensoring module sheaves on the right preserves colimits whose object universe is at most `w`. -/
@[stacks 03EP "right tensor preserves sized colimits", instance]
theorem tensorRightPreservesColimitsOfSize
    [UnivLE.{w', w}]
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfSize.{v', w'} (tensorRight G) where
  preservesColimitsOfShape := tensorRightPreservesColimitsOfShape G

/-- Tensoring module sheaves on the left preserves all colimits small in the section universe. -/
@[stacks 03EP "(2)"]
instance tensorLeftPreservesColimits
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfSize.{w, w} (tensorLeft G) :=
  tensorLeftPreservesColimitsOfSize G

/-- Tensoring module sheaves on the right preserves all colimits small in the section universe. -/
@[stacks 03EP "right tensor preserves colimits"]
instance tensorRightPreservesColimits
    (G : ringedSiteModuleCategory.{u, v, w, w} J O) :
    PreservesColimitsOfSize.{w, w} (tensorRight G) :=
  tensorRightPreservesColimitsOfSize G

end SheafOfModules.RingedSite
