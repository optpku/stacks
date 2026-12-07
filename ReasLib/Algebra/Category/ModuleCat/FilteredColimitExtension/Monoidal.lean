module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation.Monoidal

@[expose] public section

open scoped ModuleCat.MonoidalCategoryMax

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal CategoryTheory.MonoidalCategory

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

/-- Tensor–Hom adjunction for the universe-lifted module tensor structure.
The two maps are currying (with a flip) and the tensor-product lift. -/
def fpFilteredTensorLeftAdjunction {R : Type u} [CommRing R]
    (M : ModuleCat.{max u v} R) :
    tensorLeft M ⊣ (linearCoyoneda R (ModuleCat.{max u v} R)).obj (Opposite.op M) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N P =>
        { toFun := fun f => ofHom₂ (TensorProduct.curry f.hom).flip
          invFun := fun f => ofHom (TensorProduct.lift f.hom₂.flip)
          left_inv := by
            intro f
            apply hom_ext
            exact TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext fun y => rfl)
          right_inv := by
            intro f
            ext x y
            rfl }
      homEquiv_naturality_right := by
        intros
        ext x y
        rfl
      homEquiv_naturality_left_symm := by
        intros
        apply hom_ext
        exact TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext fun y => rfl) }

/-- The right tensor functor is left adjoint to the same module Hom functor;
this time currying needs no flip. -/
def fpFilteredTensorRightAdjunction {R : Type u} [CommRing R]
    (M : ModuleCat.{max u v} R) :
    tensorRight M ⊣ (linearCoyoneda R (ModuleCat.{max u v} R)).obj (Opposite.op M) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N P =>
        { toFun := fun f => ofHom₂ (TensorProduct.curry f.hom)
          invFun := fun f => ofHom (TensorProduct.lift f.hom₂)
          left_inv := by
            intro f
            apply hom_ext
            exact TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext fun y => rfl)
          right_inv := by
            intro f
            ext x y
            rfl }
      homEquiv_naturality_right := by
        intros
        ext x y
        rfl
      homEquiv_naturality_left_symm := by
        intros
        apply hom_ext
        exact TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext fun y => rfl) }

/-- Tensor product of module-valued filtered diagrams preserves the relevant
filtered colimits in each variable. -/
instance preservesColimit₂_curriedTensor
    {R : Type u} [CommRing R]
    {J₁ J₂ : Type (max u v)} [Category J₁] [Category J₂]
    [IsFiltered J₁] [IsFiltered J₂]
    (F₁ : J₁ ⥤ ModuleCat.{max u v} R) (F₂ : J₂ ⥤ ModuleCat.{max u v} R) :
    PreservesColimit₂ F₁ F₂ (curriedTensor (ModuleCat.{max u v} R)) := by
  letI (M : ModuleCat.{max u v} R) : PreservesColimit F₁ (tensorRight M) :=
    (fpFilteredTensorRightAdjunction M).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  letI (M : ModuleCat.{max u v} R) : PreservesColimit F₂ (tensorLeft M) :=
    (fpFilteredTensorLeftAdjunction M).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  exact PreservesColimit₂.of_preservesColimits_in_each_variable
    (K₁ := F₁) (K₂ := F₂) (G := curriedTensor (ModuleCat.{max u v} R))

/-- Applying a filtered-colimit-preserving functor to both variables preserves
the tensor-product filtered colimit. -/
instance preservesColimit₂_curriedTensor_map
    {J₁ J₂ : Type (max u v)} [Category J₁] [Category J₂]
    [IsFiltered J₁] [IsFiltered J₂]
    (G : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} G]
    (F₁ : J₁ ⥤ ModuleCat.{max u v} A) (F₂ : J₂ ⥤ ModuleCat.{max u v} A) :
    PreservesColimit₂ (F₁ ⋙ G) (F₂ ⋙ G)
      (curriedTensor (ModuleCat.{max u v} B)) :=
  preservesColimit₂_curriedTensor (F₁ ⋙ G) (F₂ ⋙ G)

/-- Explicit filtered-colimit presentation of a module by finitely presented
modules. -/
structure FpFilteredPresentation (X : ModuleCat.{max u v} A) where
  J : Type (max u v)
  category : SmallCategory J
  filtered : IsFiltered J
  pres : @ColimitPresentation (ModuleCat.{max u v} A) inferInstance J category X
  prop_diag_obj :
    ∀ j, isFinitePresentation.{u, max u v} A
      ((@ColimitPresentation.diag (ModuleCat.{max u v} A) inferInstance J category X
          pres).obj j)

/-- Package an explicitly supplied filtered-colimit presentation by finitely
presented modules. No presentation is selected from an existence theorem. -/
def fpFilteredPresentation (X : ModuleCat.{max u v} A)
    (J : Type (max u v)) [SmallCategory J] [IsFiltered J]
    (pres : ColimitPresentation J X)
    (prop : ∀ j, isFinitePresentation.{u, max u v} A (pres.diag.obj j)) :
    FpFilteredPresentation.{u, v} X :=
  ⟨J, ‹SmallCategory J›, ‹IsFiltered J›, pres, prop⟩

/-- Reinterpret a stage of an explicit finitely presented filtered presentation
as an object of the finitely presented full subcategory. -/
def FpFilteredPresentation.asFp {X : ModuleCat.{max u v} A}
    (p : FpFilteredPresentation.{u, v} X) (j : p.J) :
    (isFinitePresentation.{u, max u v} A).FullSubcategory :=
  @asFpCore X p.J p.category p.filtered p.pres p.prop_diag_obj j
where
  /-- Package one finitely presented stage as a full-subcategory object. -/
  asFpCore {X : ModuleCat.{max u v} A} (J : Type (max u v))
      [SmallCategory J] [IsFiltered J] (pres : ColimitPresentation J X)
      (prop : ∀ j, isFinitePresentation.{u, max u v} A (pres.diag.obj j))
      (j : J) : (isFinitePresentation.{u, max u v} A).FullSubcategory :=
    ⟨pres.diag.obj j, prop j⟩

/-- The filteredness and stagewise finite-presentation properties carried by an
explicit presentation. -/
theorem FpFilteredPresentation.spec {X : ModuleCat.{max u v} A}
    (p : FpFilteredPresentation.{u, v} X) :
    -- Local instance justification (proof-local temporary data): p.category interprets the dependent diagram p.pres in this presentation specification.
    letI : SmallCategory p.J := p.category
    IsFiltered p.J ∧
      ∀ j, isFinitePresentation.{u, max u v} A (p.pres.diag.obj j) :=
  ⟨p.filtered, p.prop_diag_obj⟩

/-- Unit comparison for an extension, transported from the monoidal functor on
finitely presented modules along the restriction isomorphism. -/
def fpFilteredColimitExtension_εIso
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι) :
    𝟙_ (ModuleCat.{max u v} B) ≅ F'.obj (𝟙_ (ModuleCat.{max u v} A)) :=
  εIso (F ⋙ (isFinitePresentation.{v, max u v} B).ι) ≪≫
    e.symm.app (𝟙_ _)

/-- Tensorator of the extension on finitely presented modules, obtained by
conjugating the monoidal tensorator along the restriction isomorphism. -/
def fpFilteredColimitExtension_μ_fp
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : (isFinitePresentation.{u, max u v} A).FullSubcategory) :
    F'.obj ((isFinitePresentation.{u, max u v} A).ι.obj X) ⊗
        F'.obj ((isFinitePresentation.{u, max u v} A).ι.obj Y) ⟶
      F'.obj
        ((isFinitePresentation.{u, max u v} A).ι.obj X ⊗
          (isFinitePresentation.{u, max u v} A).ι.obj Y) :=
  ((e.app X).hom ⊗ₘ (e.app Y).hom) ≫
    (isFinitePresentation.{v, max u v} B).ι.map (μ F X Y) ≫
      (e.inv.app (X ⊗ Y))

/-- Inverse tensorator on finitely presented modules, obtained by conjugating
the oplax tensorator along the restriction isomorphism. -/
def fpFilteredColimitExtension_δ_fp
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : (isFinitePresentation.{u, max u v} A).FullSubcategory) :
    F'.obj
        ((isFinitePresentation.{u, max u v} A).ι.obj X ⊗
          (isFinitePresentation.{u, max u v} A).ι.obj Y) ⟶
      F'.obj ((isFinitePresentation.{u, max u v} A).ι.obj X) ⊗
        F'.obj ((isFinitePresentation.{u, max u v} A).ι.obj Y) :=
  (e.app (X ⊗ Y)).hom ≫
    (isFinitePresentation.{v, max u v} B).ι.map (δ F X Y) ≫
      (e.inv.app X ⊗ₘ e.inv.app Y)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Naturality of the conjugated finite-stage μ comparison. -/
@[reassoc]
theorem fpFilteredColimitExtension_μ_fp_natural
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    {X₁ X₂ Y₁ Y₂ : (isFinitePresentation.{u, max u v} A).FullSubcategory}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (F'.map f.hom ⊗ₘ F'.map g.hom) ≫ fpFilteredColimitExtension_μ_fp F F' e X₂ Y₂ =
      fpFilteredColimitExtension_μ_fp F F' e X₁ Y₁ ≫ F'.map (f.hom ⊗ₘ g.hom) := by
  letI := Functor.Monoidal.transport e.symm
  have h := (Functor.LaxMonoidal.μ_natural ((isFinitePresentation.{u, max u v} A).ι ⋙ F') f g)
  simp [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_δ,
    Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ] at h
  simp only [fpFilteredColimitExtension_μ_fp, fpFilteredColimitExtension_δ_fp,
    Category.assoc]
  dsimp only [ObjectProperty.ι, inducedFunctor, Iso.app, Functor.comp_obj] at h ⊢
  simpa only [Category.assoc, Category.id_comp, Category.comp_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    tensorHom_id, id_whiskerRight, ModuleCat.MonoidalCategoryMax.id_tensorHom_id B] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Naturality of the conjugated finite-stage δ comparison. -/
@[reassoc]
theorem fpFilteredColimitExtension_δ_fp_natural
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    {X₁ X₂ Y₁ Y₂ : (isFinitePresentation.{u, max u v} A).FullSubcategory}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    F'.map (f.hom ⊗ₘ g.hom) ≫ fpFilteredColimitExtension_δ_fp F F' e X₂ Y₂ =
      fpFilteredColimitExtension_δ_fp F F' e X₁ Y₁ ≫ (F'.map f.hom ⊗ₘ F'.map g.hom) := by
  letI := Functor.Monoidal.transport e.symm
  have h := (Functor.OplaxMonoidal.δ_natural ((isFinitePresentation.{u, max u v} A).ι ⋙ F') f g).symm
  simp [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_δ,
    Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ] at h
  simp only [fpFilteredColimitExtension_μ_fp, fpFilteredColimitExtension_δ_fp,
    Category.assoc]
  dsimp only [ObjectProperty.ι, inducedFunctor, Iso.app, Functor.comp_obj] at h ⊢
  simpa only [Category.assoc, Category.id_comp, Category.comp_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    tensorHom_id, id_whiskerRight, ModuleCat.MonoidalCategoryMax.id_tensorHom_id B] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The finite-stage μ and δ comparisons are inverse. -/
@[reassoc (attr := simp)]
theorem fpFilteredColimitExtension_μ_fp_comp_δ_fp
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : (isFinitePresentation.{u, max u v} A).FullSubcategory) :
    fpFilteredColimitExtension_μ_fp F F' e X Y ≫
      fpFilteredColimitExtension_δ_fp F F' e X Y = 𝟙 _ := by
  letI := Functor.Monoidal.transport e.symm
  have h := (Functor.Monoidal.μ_δ ((isFinitePresentation.{u, max u v} A).ι ⋙ F') X Y)
  simp [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_δ,
    Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ] at h
  simp only [fpFilteredColimitExtension_μ_fp, fpFilteredColimitExtension_δ_fp,
    Category.assoc]
  dsimp only [ObjectProperty.ι, inducedFunctor, Iso.app, Functor.comp_obj] at h ⊢
  simpa only [Category.assoc, Category.id_comp, Category.comp_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    tensorHom_id, id_whiskerRight, ModuleCat.MonoidalCategoryMax.id_tensorHom_id B] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The finite-stage δ and μ comparisons are inverse. -/
@[reassoc (attr := simp)]
theorem fpFilteredColimitExtension_δ_fp_comp_μ_fp
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : (isFinitePresentation.{u, max u v} A).FullSubcategory) :
    fpFilteredColimitExtension_δ_fp F F' e X Y ≫
      fpFilteredColimitExtension_μ_fp F F' e X Y = 𝟙 _ := by
  letI := Functor.Monoidal.transport e.symm
  have h := (Functor.Monoidal.δ_μ ((isFinitePresentation.{u, max u v} A).ι ⋙ F') X Y)
  simp [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_δ,
    Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ] at h
  simp only [fpFilteredColimitExtension_μ_fp, fpFilteredColimitExtension_δ_fp,
    Category.assoc]
  dsimp only [ObjectProperty.ι, inducedFunctor, Iso.app, Functor.comp_obj] at h ⊢
  simp only [Category.assoc, Category.id_comp, Category.comp_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    tensorHom_id, id_whiskerRight, ModuleCat.MonoidalCategoryMax.id_tensorHom_id B]
  erw [ModuleCat.MonoidalCategoryMax.id_tensorHom_id B, Category.id_comp]
  exact h

set_option backward.defeqAttrib.useBackward true in
/-- Cocone whose components are the finitely presented tensorator followed by
the maps of two filtered-colimit presentations. -/
noncomputable def fpFilteredColimitExtension_μCocone
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : ModuleCat.{max u v} A)
    (JX JY : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j)) :
    Cocone (externalProduct (presX.diag ⋙ F') (presY.diag ⋙ F')) where
  pt := F'.obj (X ⊗ Y)
  ι :=
    { app := fun jk ↦
        fpFilteredColimitExtension_μ_fp F F' e
            ⟨presX.diag.obj jk.1, propX jk.1⟩
            ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
          F'.map (presX.ι.app jk.1 ⊗ₘ presY.ι.app jk.2)
      naturality := by
        intro jk jk' fg
        simp only [externalProductBifunctor_obj_map, Functor.comp_map,
          ← ModuleCat.MonoidalCategoryMax.tensorHom_def B, Functor.const_obj_map]
        change (F'.map (presX.diag.map fg.1) ⊗ₘ F'.map (presY.diag.map fg.2)) ≫
          (fpFilteredColimitExtension_μ_fp F F' e
            ⟨presX.diag.obj jk'.1, propX jk'.1⟩
            ⟨presY.diag.obj jk'.2, propY jk'.2⟩ ≫ _) = _ ≫ 𝟙 _
        erw [Category.comp_id, ← Category.assoc,
          fpFilteredColimitExtension_μ_fp_natural F F' e
            (ObjectProperty.homMk (X := ⟨_, propX jk.1⟩) (Y := ⟨_, propX jk'.1⟩) (presX.diag.map fg.1))
            (ObjectProperty.homMk (X := ⟨_, propY jk.2⟩) (Y := ⟨_, propY jk'.2⟩) (presY.diag.map fg.2)),
          Category.assoc, ← F'.map_comp, tensorHom_comp_tensorHom]
        dsimp only [ObjectProperty.homMk]
        erw [presX.ι.naturality fg.1, presY.ι.naturality fg.2]
        simp only [Functor.const_obj_map]
        erw [Category.comp_id, Category.comp_id]
        rfl }

/-- Tensorator for an extension that preserves filtered colimits, constructed
from tensor-product colimit universal properties for the supplied presentations.
The map is the unique descent of `fpFilteredColimitExtension_μCocone`. -/
noncomputable def fpFilteredColimitExtension_μ
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    (X Y : ModuleCat.{max u v} A)
    (pX : FpFilteredPresentation.{u, v} X)
    (pY : FpFilteredPresentation.{u, v} Y) :
    F'.obj X ⊗ F'.obj Y ⟶ F'.obj (X ⊗ Y) :=
  @μCore X Y
    pX.J pX.category
    pX.filtered
    pY.J pY.category
    pY.filtered
    pX.pres pY.pres
    pX.prop_diag_obj pY.prop_diag_obj
where
  /-- The tensorator obtained by descending the tensor-product cocone of two
  filtered-colimit presentations. -/
  μCore {X Y : ModuleCat.{max u v} A}
      (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
      (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
      (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
      (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
      (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j)) :
      F'.obj X ⊗ F'.obj Y ⟶ F'.obj (X ⊗ Y) :=
    (IsColimit.tensor₂
        (isColimitOfPreserves F' presX.isColimit)
        (isColimitOfPreserves F' presY.isColimit)).desc
      (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY)

/-- For every pair of finite filtered presentations, the μ comparison is
characterized uniquely by its composites with all stage maps. -/
theorem fpFilteredColimitExtension_μCore_eq_iff
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    {X Y : ModuleCat.{max u v} A}
    (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j))
    (m : F'.obj X ⊗ F'.obj Y ⟶ F'.obj (X ⊗ Y)) :
    m = fpFilteredColimitExtension_μ.μCore F F' e
      JX JY presX presY propX propY ↔
    ∀ jk : JX × JY,
      ((F'.mapCocone { pt := X, ι := presX.ι }).tensor₂
        (F'.mapCocone { pt := Y, ι := presY.ι })).ι.app jk ≫ m =
        (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY).ι.app jk := by
  let hc := IsColimit.tensor₂
    (isColimitOfPreserves F' presX.isColimit)
    (isColimitOfPreserves F' presY.isColimit)
  change m = hc.desc (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY) ↔ _
  constructor
  · intro h
    subst m
    exact hc.fac (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY)
  · intro h
    exact hc.uniq (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY) m h

set_option backward.defeqAttrib.useBackward true in
/-- Finite-stage inverse comparisons form a cocone on the mapped tensor diagram. -/
noncomputable def fpFilteredColimitExtension_δCocone
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (X Y : ModuleCat.{max u v} A)
    (JX JY : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j)) :
    Cocone (externalProduct presX.diag presY.diag ⋙ F') where
  pt := F'.obj X ⊗ F'.obj Y
  ι :=
    { app := fun jk ↦
        fpFilteredColimitExtension_δ_fp F F' e
            ⟨presX.diag.obj jk.1, propX jk.1⟩
            ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
          (F'.map (presX.ι.app jk.1) ⊗ₘ F'.map (presY.ι.app jk.2))
      naturality := by
        intro jk jk' fg
        simp only [externalProductBifunctor_obj_map, Functor.comp_map,
          ← ModuleCat.MonoidalCategoryMax.tensorHom_def A, Functor.const_obj_map]
        change F'.map (presX.diag.map fg.1 ⊗ₘ presY.diag.map fg.2) ≫
          (fpFilteredColimitExtension_δ_fp F F' e
            ⟨presX.diag.obj jk'.1, propX jk'.1⟩
            ⟨presY.diag.obj jk'.2, propY jk'.2⟩ ≫ _) = _ ≫ 𝟙 _
        erw [Category.comp_id, ← Category.assoc,
          fpFilteredColimitExtension_δ_fp_natural F F' e
            (ObjectProperty.homMk (X := ⟨_, propX jk.1⟩) (Y := ⟨_, propX jk'.1⟩) (presX.diag.map fg.1))
            (ObjectProperty.homMk (X := ⟨_, propY jk.2⟩) (Y := ⟨_, propY jk'.2⟩) (presY.diag.map fg.2)),
          Category.assoc, tensorHom_comp_tensorHom, ← F'.map_comp, ← F'.map_comp]
        dsimp only [ObjectProperty.homMk]
        erw [presX.ι.naturality fg.1, presY.ι.naturality fg.2]
        simp only [Functor.const_obj_map]
        erw [Category.comp_id, Category.comp_id]
        rfl }

/-- Inverse tensorator for an extension, obtained by unique descent from the tensor
of the supplied filtered presentations and the oplax tensorator on finite stages. -/
noncomputable def fpFilteredColimitExtension_δ
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    (X Y : ModuleCat.{max u v} A)
    (pX : FpFilteredPresentation.{u, v} X)
    (pY : FpFilteredPresentation.{u, v} Y) :
    F'.obj (X ⊗ Y) ⟶ F'.obj X ⊗ F'.obj Y :=
  @δCore X Y
    pX.J pX.category
    pX.filtered
    pY.J pY.category
    pY.filtered
    pX.pres pY.pres
    pX.prop_diag_obj pY.prop_diag_obj
where
  /-- The inverse tensorator obtained by descending the tensor-product cocone of
  two filtered-colimit presentations. -/
  δCore {X Y : ModuleCat.{max u v} A}
      (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
      (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
      (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
      (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
      (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j)) :
      F'.obj (X ⊗ Y) ⟶ F'.obj X ⊗ F'.obj Y :=
    (isColimitOfPreserves F' (IsColimit.tensor₂ presX.isColimit presY.isColimit)).desc
      (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY)

/-- For every pair of finite filtered presentations, the δ comparison is
characterized uniquely by its composites with all stage maps. -/
theorem fpFilteredColimitExtension_δCore_eq_iff
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    {X Y : ModuleCat.{max u v} A}
    (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j))
    (m : F'.obj (X ⊗ Y) ⟶ F'.obj X ⊗ F'.obj Y) :
    m = fpFilteredColimitExtension_δ.δCore F F' e
      JX JY presX presY propX propY ↔
    ∀ jk : JX × JY,
      (F'.mapCocone
        (({ pt := X, ι := presX.ι } : Cocone presX.diag).tensor₂
          { pt := Y, ι := presY.ι })).ι.app jk ≫ m =
        (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY).ι.app jk := by
  let hc := isColimitOfPreserves F' (IsColimit.tensor₂ presX.isColimit presY.isColimit)
  change m = hc.desc (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY) ↔ _
  constructor
  · intro h
    subst m
    exact hc.fac (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY)
  · intro h
    exact hc.uniq (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY) m h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The descended μ comparison is inverse to the descended δ comparison. -/
theorem fpFilteredColimitExtension_μCore_comp_δCore
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    {X Y : ModuleCat.{max u v} A}
    (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j))
    : fpFilteredColimitExtension_μ.μCore F F' e JX JY presX presY propX propY ≫
      fpFilteredColimitExtension_δ.δCore F F' e JX JY presX presY propX propY = 𝟙 _ := by
  let hμ := IsColimit.tensor₂ (isColimitOfPreserves F' presX.isColimit)
    (isColimitOfPreserves F' presY.isColimit)
  let hδ := isColimitOfPreserves F' (IsColimit.tensor₂ presX.isColimit presY.isColimit)
  apply hμ.hom_ext
  intro jk
  have facμ := hμ.fac
    (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY) jk
  have facδ := hδ.fac
    (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY) jk
  simp only [Cocone.tensor₂, Functor.mapCocone₂_ι_app, curriedTensor_map_app,
    curriedTensor_obj_map, Functor.mapCocone_ι_app, ← ModuleCat.MonoidalCategoryMax.tensorHom_def B,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def A] at facμ facδ
  change (F'.map (presX.ι.app jk.1) ⊗ₘ F'.map (presY.ι.app jk.2)) ≫
    fpFilteredColimitExtension_μ.μCore F F' e JX JY presX presY propX propY =
      fpFilteredColimitExtension_μ_fp F F' e
        ⟨presX.diag.obj jk.1, propX jk.1⟩ ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
        F'.map (presX.ι.app jk.1 ⊗ₘ presY.ι.app jk.2) at facμ
  change F'.map (presX.ι.app jk.1 ⊗ₘ presY.ι.app jk.2) ≫
    fpFilteredColimitExtension_δ.δCore F F' e JX JY presX presY propX propY =
      fpFilteredColimitExtension_δ_fp F F' e
        ⟨presX.diag.obj jk.1, propX jk.1⟩ ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
        (F'.map (presX.ι.app jk.1) ⊗ₘ F'.map (presY.ι.app jk.2)) at facδ
  simp only [Cocone.tensor₂, Functor.mapCocone₂_ι_app, curriedTensor_map_app,
    curriedTensor_obj_map, Functor.mapCocone_ι_app,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def B,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def A]
  change _ ≫ (_ ≫ _) = _ ≫ 𝟙 _
  erw [← Category.assoc, facμ, Category.assoc, facδ,
    ← Category.assoc, fpFilteredColimitExtension_μ_fp_comp_δ_fp,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The descended δ comparison is inverse to the descended μ comparison. -/
theorem fpFilteredColimitExtension_δCore_comp_μCore
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    {X Y : ModuleCat.{max u v} A}
    (JX : Type (max u v)) [SmallCategory JX] [IsFiltered JX]
    (JY : Type (max u v)) [SmallCategory JY] [IsFiltered JY]
    (presX : ColimitPresentation JX X) (presY : ColimitPresentation JY Y)
    (propX : ∀ j, isFinitePresentation.{u, max u v} A (presX.diag.obj j))
    (propY : ∀ j, isFinitePresentation.{u, max u v} A (presY.diag.obj j))
    : fpFilteredColimitExtension_δ.δCore F F' e JX JY presX presY propX propY ≫
      fpFilteredColimitExtension_μ.μCore F F' e JX JY presX presY propX propY = 𝟙 _ := by
  let hμ := IsColimit.tensor₂ (isColimitOfPreserves F' presX.isColimit)
    (isColimitOfPreserves F' presY.isColimit)
  let hδ := isColimitOfPreserves F' (IsColimit.tensor₂ presX.isColimit presY.isColimit)
  apply hδ.hom_ext
  intro jk
  have facμ := hμ.fac
    (fpFilteredColimitExtension_μCocone F F' e X Y JX JY presX presY propX propY) jk
  have facδ := hδ.fac
    (fpFilteredColimitExtension_δCocone F F' e X Y JX JY presX presY propX propY) jk
  simp only [Cocone.tensor₂, Functor.mapCocone₂_ι_app, curriedTensor_map_app,
    curriedTensor_obj_map, Functor.mapCocone_ι_app, ← ModuleCat.MonoidalCategoryMax.tensorHom_def B,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def A] at facμ facδ
  change (F'.map (presX.ι.app jk.1) ⊗ₘ F'.map (presY.ι.app jk.2)) ≫
    fpFilteredColimitExtension_μ.μCore F F' e JX JY presX presY propX propY =
      fpFilteredColimitExtension_μ_fp F F' e
        ⟨presX.diag.obj jk.1, propX jk.1⟩ ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
        F'.map (presX.ι.app jk.1 ⊗ₘ presY.ι.app jk.2) at facμ
  change F'.map (presX.ι.app jk.1 ⊗ₘ presY.ι.app jk.2) ≫
    fpFilteredColimitExtension_δ.δCore F F' e JX JY presX presY propX propY =
      fpFilteredColimitExtension_δ_fp F F' e
        ⟨presX.diag.obj jk.1, propX jk.1⟩ ⟨presY.diag.obj jk.2, propY jk.2⟩ ≫
        (F'.map (presX.ι.app jk.1) ⊗ₘ F'.map (presY.ι.app jk.2)) at facδ
  simp only [Cocone.tensor₂, Functor.mapCocone₂_ι_app, curriedTensor_map_app,
    curriedTensor_obj_map, Functor.mapCocone_ι_app,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def B,
    ← ModuleCat.MonoidalCategoryMax.tensorHom_def A]
  change _ ≫ (_ ≫ _) = _ ≫ 𝟙 _
  erw [← Category.assoc, facδ, Category.assoc, facμ,
    ← Category.assoc, fpFilteredColimitExtension_δ_fp_comp_μ_fp,
    Category.id_comp]

/-- The monoidal structure on a filtered-colimit-preserving extension induced by
the monoidal structure on its finitely presented restriction. -/
@[reducible]
noncomputable def fpFilteredColimitExtension_monoidal
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    (p : ∀ X : ModuleCat.{max u v} A, FpFilteredPresentation.{u, v} X)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F'] :
    F'.Monoidal where
  ε := (fpFilteredColimitExtension_εIso F F' e).hom
  η := (fpFilteredColimitExtension_εIso F F' e).inv
  μ := fun X Y ↦ fpFilteredColimitExtension_μ F F' e X Y (p X) (p Y)
  δ := fun X Y ↦ fpFilteredColimitExtension_δ F F' e X Y (p X) (p Y)
  μ_natural_left := sorry
  μ_natural_right := sorry
  associativity := sorry
  left_unitality := sorry
  right_unitality := sorry
  δ_natural_left := sorry
  δ_natural_right := sorry
  oplax_associativity := sorry
  oplax_left_unitality := sorry
  oplax_right_unitality := sorry
  ε_η := by
    exact (fpFilteredColimitExtension_εIso F F' e).hom_inv_id
  η_ε := by
    exact (fpFilteredColimitExtension_εIso F F' e).inv_hom_id
  μ_δ := by
    intro X Y
    letI := (p X).category
    letI := (p Y).category
    letI := (p X).filtered
    letI := (p Y).filtered
    exact fpFilteredColimitExtension_μCore_comp_δCore F F' e
      (p X).J (p Y).J (p X).pres (p Y).pres (p X).prop_diag_obj (p Y).prop_diag_obj
  δ_μ := by
    intro X Y
    letI := (p X).category
    letI := (p Y).category
    letI := (p X).filtered
    letI := (p Y).filtered
    exact fpFilteredColimitExtension_δCore_comp_μCore F F' e
      (p X).J (p Y).J (p X).pres (p Y).pres (p X).prop_diag_obj (p Y).prop_diag_obj

/-- The unit comparison of the extension has the expected inverse composite. -/
theorem fpFilteredColimitExtension_εIso_hom_inv_id
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι) :
    (fpFilteredColimitExtension_εIso F F' e).hom ≫
      (fpFilteredColimitExtension_εIso F F' e).inv = 𝟙 _ :=
  (fpFilteredColimitExtension_εIso F F' e).hom_inv_id

set_option backward.defeqAttrib.useBackward true in
/-- The extension tensorator restricts to the conjugated finite-stage
tensorator. -/
theorem fpFilteredColimitExtension_μ_restrict
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    (X Y : (isFinitePresentation.{u, max u v} A).FullSubcategory)
    (pX : FpFilteredPresentation.{u, v} X.obj)
    (pY : FpFilteredPresentation.{u, v} Y.obj) :
    fpFilteredColimitExtension_μ F F' e
        ((isFinitePresentation.{u, max u v} A).ι.obj X)
        ((isFinitePresentation.{u, max u v} A).ι.obj Y) pX pY =
      fpFilteredColimitExtension_μ_fp F F' e X Y := by
  letI := pX.category
  letI := pY.category
  letI := pX.filtered
  letI := pY.filtered
  symm
  apply (fpFilteredColimitExtension_μCore_eq_iff F F' e
    pX.J pY.J pX.pres pY.pres pX.prop_diag_obj pY.prop_diag_obj _).2
  intro jk
  have h := fpFilteredColimitExtension_μ_fp_natural F F' e
    (ObjectProperty.homMk (X := ⟨_, pX.prop_diag_obj jk.1⟩) (Y := X) (pX.pres.ι.app jk.1))
    (ObjectProperty.homMk (X := ⟨_, pY.prop_diag_obj jk.2⟩) (Y := Y) (pY.pres.ι.app jk.2))
  simp only [Cocone.tensor₂, Functor.mapCocone₂_ι_app, curriedTensor_map_app,
    curriedTensor_obj_map, Functor.mapCocone_ι_app,
    ModuleCat.MonoidalCategoryMax.tensorHom_def B,
    fpFilteredColimitExtension_μCocone, ObjectProperty.homMk] at h ⊢
  convert h using 1 <;> rfl

/-- The extension tensorator followed by its inverse tensorator is the identity. -/
theorem fpFilteredColimitExtension_μ_comp_δ
    (F : (isFinitePresentation.{u, max u v} A).FullSubcategory ⥤
      (isFinitePresentation.{v, max u v} B).FullSubcategory)
    [F.Monoidal]
    (F' : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} B)
    (e : (isFinitePresentation.{u, max u v} A).ι ⋙ F' ≅
      F ⋙ (isFinitePresentation.{v, max u v} B).ι)
    [PreservesFilteredColimitsOfSize.{max u v, max u v} F']
    (X Y : ModuleCat.{max u v} A)
    (pX : FpFilteredPresentation.{u, v} X)
    (pY : FpFilteredPresentation.{u, v} Y) :
    fpFilteredColimitExtension_μ F F' e X Y pX pY ≫
      fpFilteredColimitExtension_δ F F' e X Y pX pY = 𝟙 _ := by
  letI := pX.category
  letI := pY.category
  letI := pX.filtered
  letI := pY.filtered
  exact fpFilteredColimitExtension_μCore_comp_δCore F F' e
    pX.J pY.J pX.pres pY.pres pX.prop_diag_obj pY.prop_diag_obj

end ModuleCat
