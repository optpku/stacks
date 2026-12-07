module

public import Mathlib.CategoryTheory.Center.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linearity over global sections

The ring of global sections of a ringed space acts canonically on its category of module sheaves.
The action is constructed through the categorical center, so scalar notation is available without
rebuilding local instances in downstream files.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GlobalSections

variable {X : RingedSpace.{u}}

/-- Restriction of global functions to an open subset. -/
abbrev restrict (X : RingedSpace.{u}) (U : Opens X.carrier) :
    globalSectionsRing X ⟶ sectionsRingOnOpen X U :=
  X.presheaf.map (Opens.leTop U).op

/-- Multiplication by a global function on the sections of a module sheaf over one open. -/
noncomputable abbrev mulApp
    (f : globalSectionsRing X) (M : X.Modules) (U : (Opens X.carrier)ᵒᵖ) :
    M.val.obj U ⟶ M.val.obj U :=
  ModuleCat.ofHom
    (LinearMap.lsmul (X.presheaf.obj U) (M.val.obj U)
      ((restrict X U.unop).hom f))

/-- Multiplication by a global function commutes with restriction maps. -/
theorem mulApp_naturality
    (f : globalSectionsRing X) (M : X.Modules)
    {U V : (Opens X.carrier)ᵒᵖ} (i : U ⟶ V) :
    M.val.map i ≫
        (ModuleCat.restrictScalars ((X.presheaf.map i).hom)).map (mulApp f M V) =
      mulApp f M U ≫ M.val.map i := by
  ext x
  change ((restrict X V.unop).hom f) •
      (show M.val.obj V from (M.val.map i).hom x) =
    (M.val.map i).hom (((restrict X U.unop).hom f) • x)
  calc
    ((restrict X V.unop).hom f) • (show M.val.obj V from (M.val.map i).hom x) =
        ((X.presheaf.map i).hom ((restrict X U.unop).hom f)) •
          (show M.val.obj V from (M.val.map i).hom x) := by
      congr 1
      change (X.ringCatSheaf.obj.map (Opens.leTop V.unop).op).hom f =
        (X.ringCatSheaf.obj.map i).hom
          ((X.ringCatSheaf.obj.map (Opens.leTop U.unop).op).hom f)
      rw [← ConcreteCategory.comp_apply, ← X.ringCatSheaf.obj.map_comp]
      congr 1
    _ = (M.val.map i).hom (((restrict X U.unop).hom f) • x) :=
      (M.val.map_smul i ((restrict X U.unop).hom f) x).symm

/-- Multiplication by a global function as an endomorphism of a module sheaf. -/
noncomputable def mul (f : globalSectionsRing X) (M : X.Modules) : M ⟶ M where
  val.app U := mulApp f M U
  val.naturality i := mulApp_naturality f M i

/-- Module-sheaf morphisms commute with multiplication by a global function. -/
theorem mul_naturality
    (f : globalSectionsRing X) {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ mul f N = mul f M ≫ φ := by
  ext U x
  dsimp [mul, mulApp]
  exact ((φ.val.app U).hom.map_smul ((restrict X U.unop).hom f) x).symm

/-- A global function determines a central endomorphism of the category of module sheaves. -/
noncomputable def center (f : globalSectionsRing X) : CatCenter X.Modules where
  app M := mul f M
  naturality := fun {M N} φ ↦ mul_naturality f (M := M) (N := N) φ

/-- The unit global function acts as the identity central endomorphism. -/
theorem center_one (X : RingedSpace.{u}) :
    center (1 : globalSectionsRing X) = 1 := by
  apply CatCenter.ext
  intro M
  ext U x
  dsimp [center, mul, mulApp]
  change ((restrict X U.unop).hom (1 : globalSectionsRing X)) • x = x
  rw [map_one]
  exact one_smul _ _

/-- Multiplication of global functions agrees with multiplication in the categorical center. -/
theorem center_mul (f g : globalSectionsRing X) :
    center (f * g) = center f * center g := by
  apply CatCenter.ext
  intro M
  ext U x
  dsimp [center, mul, mulApp]
  change ((restrict X U.unop).hom (f * g)) • x =
    ((restrict X U.unop).hom f) • (((restrict X U.unop).hom g) • x)
  rw [map_mul, mul_smul]

/-- The zero global function acts as the zero central endomorphism. -/
theorem center_zero (X : RingedSpace.{u}) :
    center (0 : globalSectionsRing X) = 0 := by
  apply CatCenter.ext
  intro M
  ext U x
  dsimp [center, mul, mulApp]
  change ((restrict X U.unop).hom (0 : globalSectionsRing X)) • x = 0
  rw [map_zero]
  exact zero_smul _ _

/-- Addition of global functions agrees with addition in the categorical center. -/
theorem center_add (f g : globalSectionsRing X) :
    center (f + g) = center f + center g := by
  apply CatCenter.ext
  intro M
  ext U x
  dsimp [center, mul, mulApp]
  change ((restrict X U.unop).hom (f + g)) • x =
    ((restrict X U.unop).hom f) • x + ((restrict X U.unop).hom g) • x
  rw [map_add]
  exact add_smul _ _ _

/-- The canonical ring homomorphism from global functions to central endomorphisms of module
sheaves. -/
noncomputable def centerHom (X : RingedSpace.{u}) :
    globalSectionsRing X →+* CatCenter X.Modules where
  toFun := center
  map_one' := center_one X
  map_mul' := center_mul
  map_zero' := center_zero X
  map_add' := center_add

/-- The category of module sheaves is canonically linear over the ring of global functions. -/
noncomputable instance instLinear (X : RingedSpace.{u}) :
    Linear (globalSectionsRing X) X.Modules :=
  Linear.ofRingMorphism (centerHom X)

/-- Categorical scalar multiplication by a global function is the explicit sectionwise
multiplication endomorphism. -/
@[simp]
theorem smul_id_eq_mul (f : globalSectionsRing X) (M : X.Modules) :
    f • 𝟙 M = mul f M := sorry

end AlgebraicGeometry.RingedSpace.GlobalSections

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- Multiplication by a global section on a module sheaf, exposed at the ringed-space layer. -/
noncomputable abbrev globalSectionMul (f : globalSectionsRing X) (M : X.Modules) : M ⟶ M :=
  GlobalSections.mul f M

end AlgebraicGeometry.RingedSpace
