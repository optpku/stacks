module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.RestrictScalars
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.Lift

/-!
# Symmetric powers of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise symmetric-power
presheaf of a presheaf of modules over the underlying ring presheaf.  Restriction maps use the
bundled scalar-restriction target, so the construction does not replace ambient module instances.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The underlying ring-valued presheaf of the commutative ring presheaf `𝒪`. -/
abbrev RingPresheaf := CategoryTheory.Presheaf.ringPresheafOfComm 𝒪

/-- A section module, viewed over the corresponding commutative section ring. -/
abbrev sectionObj (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  F.obj U

/-- A module-presheaf restriction map, viewed along the corresponding commutative ring map. -/
abbrev restriction (F : PresheafOfModules.{w} (RingPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    sectionObj 𝒪 F U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (sectionObj 𝒪 F V) :=
  F.map i

/-- The degree-`n` symmetric power of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).symmetricPower n

/-- The restriction morphism on sectionwise degree-`n` symmetric powers. -/
noncomputable def map (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    obj 𝒪 F n U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (obj 𝒪 F n V) :=
  ModuleCat.symmetricPower.mapRestrictScalars (𝒪.map i).hom (restriction 𝒪 F i) n

/-- The symmetric-power restriction morphism acts entrywise on pure symmetric tensors. -/
@[simp]
theorem map_mk (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : SymmetricPower.UFin n → sectionObj 𝒪 F U) :
    map 𝒪 F n i
        (ModuleCat.symmetricPower.mk (R := 𝒪.obj U) (M := sectionObj 𝒪 F U) m) =
      ModuleCat.symmetricPower.mk (R := 𝒪.obj V) (M := sectionObj 𝒪 F V)
        (fun j ↦ restriction 𝒪 F i (m j)) := by
  exact ModuleCat.symmetricPower.mapRestrictScalars_mk _ _ n m

/-- The sectionwise symmetric-power restriction morphism preserves identity morphisms. -/
theorem map_id (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) (U : Cᵒᵖ) :
    map 𝒪 F n (𝟙 U) =
      (ModuleCat.restrictScalarsId' (𝒪.map (𝟙 U)).hom
        (congrArg CommRingCat.Hom.hom (𝒪.map_id U))).inv.app (obj 𝒪 F n U) := by
  unfold map restriction
  rw [F.map_id]
  exact ModuleCat.symmetricPower.mapRestrictScalars_id (R := 𝒪.obj U)
    (𝒪.map (𝟙 U)).hom (congrArg CommRingCat.Hom.hom (𝒪.map_id U))
    (sectionObj 𝒪 F U) n

/-- The sectionwise symmetric-power restriction morphism preserves composition. -/
theorem map_comp (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    map 𝒪 F n (i ≫ j) =
      map 𝒪 F n i ≫
        (ModuleCat.restrictScalars (𝒪.map i).hom).map (map 𝒪 F n j) ≫
        (ModuleCat.restrictScalarsComp' (𝒪.map i).hom (𝒪.map j).hom
          (𝒪.map (i ≫ j)).hom (congrArg CommRingCat.Hom.hom (𝒪.map_comp i j))).inv.app
          (obj 𝒪 F n W) := by
  unfold map restriction
  rw [F.map_comp]
  exact ModuleCat.symmetricPower.mapRestrictScalars_comp
    (R := 𝒪.obj U) (S := 𝒪.obj V) (T := 𝒪.obj W)
    (M := sectionObj 𝒪 F U) (N := sectionObj 𝒪 F V) (P := sectionObj 𝒪 F W)
    (𝒪.map i).hom (𝒪.map j).hom (𝒪.map (i ≫ j)).hom
    (congrArg CommRingCat.Hom.hom (𝒪.map_comp i j))
    (restriction 𝒪 F i) (restriction 𝒪 F j) n

/-- The sectionwise degree-`n` symmetric-power presheaf of `F`. -/
noncomputable def presheaf (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) :
    PresheafOfModules.{w} (RingPresheaf 𝒪) where
  obj := obj 𝒪 F n
  map := map 𝒪 F n
  map_id := map_id 𝒪 F n
  map_comp := map_comp 𝒪 F n

/-- A component of a module-presheaf morphism, viewed over the commutative section ring. -/
abbrev homApp {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (U : Cᵒᵖ) : sectionObj 𝒪 F U ⟶ sectionObj 𝒪 G U :=
  f.app U

/-- Naturality of the sectionwise symmetric-power maps induced by a morphism of module
presheaves. -/
theorem hom_naturality {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (n : ℕ) {U V : Cᵒᵖ} (i : U ⟶ V) :
    map 𝒪 F n i ≫
        (ModuleCat.restrictScalars (𝒪.map i).hom).map
          (ModuleCat.symmetricPower.map (homApp 𝒪 f V) n) =
      ModuleCat.symmetricPower.map (homApp 𝒪 f U) n ≫ map 𝒪 G n i := by
  apply ModuleCat.hom_ext
  apply SymmetricPower.linearMap_ext
  intro m
  change ModuleCat.symmetricPower.map (homApp 𝒪 f V) n
      (map 𝒪 F n i (ModuleCat.symmetricPower.mk m)) =
    map 𝒪 G n i
      (ModuleCat.symmetricPower.map (homApp 𝒪 f U) n (ModuleCat.symmetricPower.mk m))
  rw [map_mk, ModuleCat.symmetricPower.map_mk, ModuleCat.symmetricPower.map_mk, map_mk]
  congr 1
  funext j
  exact PresheafOfModules.naturality_apply f i (m j)

/-- The morphism on sectionwise symmetric-power presheaves induced by a morphism of module
presheaves. -/
noncomputable def hom {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (n : ℕ) : presheaf 𝒪 F n ⟶ presheaf 𝒪 G n where
  app U := ModuleCat.symmetricPower.map (homApp 𝒪 f U) n
  naturality := hom_naturality 𝒪 f n

/-- The induced morphism of symmetric-power presheaves acts entrywise on pure symmetric
tensors. -/
@[simp]
theorem hom_app_mk {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (n : ℕ) (U : Cᵒᵖ) (m : SymmetricPower.UFin n → sectionObj 𝒪 F U) :
    (hom 𝒪 f n).app U
        (ModuleCat.symmetricPower.mk (R := 𝒪.obj U) (M := sectionObj 𝒪 F U) m) =
      ModuleCat.symmetricPower.mk (R := 𝒪.obj U) (M := sectionObj 𝒪 G U)
        (fun j ↦ homApp 𝒪 f U (m j)) := by
  exact ModuleCat.symmetricPower.map_mk _ m

/-- The symmetric-power construction sends an identity morphism to an identity morphism. -/
theorem hom_id (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) :
    hom 𝒪 (𝟙 F) n = 𝟙 (presheaf 𝒪 F n) := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.symmetricPower.map_id _ n

/-- The symmetric-power construction preserves composition of module-presheaf morphisms. -/
theorem hom_comp {F G H : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (g : G ⟶ H) (n : ℕ) :
    hom 𝒪 (f ≫ g) n = hom 𝒪 f n ≫ hom 𝒪 g n := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.symmetricPower.map_comp _ _ n

/-- The degree-`n` sectionwise symmetric-power endofunctor on module presheaves. -/
noncomputable def functor (n : ℕ) :
    PresheafOfModules.{w} (RingPresheaf 𝒪) ⥤
      PresheafOfModules.{w} (RingPresheaf 𝒪) where
  obj F := presheaf 𝒪 F n
  map f := hom 𝒪 f n
  map_id F := hom_id 𝒪 F n
  map_comp f g := hom_comp 𝒪 f g n

end PresheafOfModules.SymmetricPower
