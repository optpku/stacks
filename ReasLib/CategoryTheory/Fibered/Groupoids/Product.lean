module

public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.Naturality
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Lift
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift

/-!
# Binary products of categories fibred in groupoids

The product over a common base is the two-fibre product of the canonical base projections.
The universal lift of the cone induced by two morphisms gives their product morphism.
The `TwoULift` namespace supports independent total-Hom universes and uses the literal
componentwise lift, with object and morphism projection computations.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v w vS

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]

/-- The binary product of categories fibred in groupoids over `C`, realized as the 2-fibre
product of their canonical projections to the identity fibration. -/
abbrev prod (X Y : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C) :
    FiberedCategoryOver.Groupoids.{u, v, max u v, v} C :=
  TwoFibreProduct.apex X.baseProjection Y.baseProjection

variable {X₁ X₂ Y₁ Y₂ : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}

/-- Two morphisms induce a cone over the base projections of their targets. -/
private noncomputable def prodMap.cone (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    PseudoPullbackCone Y₁.baseProjection Y₂.baseProjection where
  pt := prod X₁ X₂
  fst := TwoFibreProduct.fst X₁.baseProjection X₂.baseProjection ≫ f₁
  snd := TwoFibreProduct.snd X₁.baseProjection X₂.baseProjection ≫ f₂
  iso :=
    (α_ _ _ _) ≪≫
      whiskerLeftIso (TwoFibreProduct.fst X₁.baseProjection X₂.baseProjection)
        (baseProjection.naturality f₁) ≪≫
      TwoFibreProduct.comparisonIso X₁.baseProjection X₂.baseProjection ≪≫
      whiskerLeftIso (TwoFibreProduct.snd X₁.baseProjection X₂.baseProjection)
        (baseProjection.naturality f₂).symm ≪≫
      (α_ _ _ _).symm

/-- The product of 1-morphisms of categories fibred in groupoids, as a 1-morphism
`prod X₁ X₂ ⟶ prod Y₁ Y₂`. -/
noncomputable def prodMap (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prod X₁ X₂ ⟶ prod Y₁ Y₂ :=
  PseudoPullbackCone.lift
    (CategoryTheory.FiberedCategoryOver.Groupoids.prodMap.cone f₁ f₂)
    (TwoFibreProduct.cone Y₁.baseProjection Y₂.baseProjection)

/-- The product 1-morphism commutes with first projections up to the canonical invertible
2-cell. -/
noncomputable def prodMap.fstIso (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prodMap f₁ f₂ ≫ TwoFibreProduct.fst Y₁.baseProjection Y₂.baseProjection ≅
      TwoFibreProduct.fst X₁.baseProjection X₂.baseProjection ≫ f₁ :=
  PseudoPullbackCone.lift.fstIso
    (CategoryTheory.FiberedCategoryOver.Groupoids.prodMap.cone f₁ f₂)
    (TwoFibreProduct.cone Y₁.baseProjection Y₂.baseProjection)

/-- The product 1-morphism commutes with second projections up to the canonical invertible
2-cell. -/
noncomputable def prodMap.sndIso (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prodMap f₁ f₂ ≫ TwoFibreProduct.snd Y₁.baseProjection Y₂.baseProjection ≅
      TwoFibreProduct.snd X₁.baseProjection X₂.baseProjection ≫ f₂ :=
  PseudoPullbackCone.lift.sndIso
    (CategoryTheory.FiberedCategoryOver.Groupoids.prodMap.cone f₁ f₂)
    (TwoFibreProduct.cone Y₁.baseProjection Y₂.baseProjection)

namespace TwoULift

/-- The binary product of categories fibred in groupoids over `C`, realized as the 2-fibre
product of their canonical projections to the identity fibration. -/
abbrev prod (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C) :
    FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C :=
  TwoFibreProduct.apex (baseProjection X) (baseProjection Y)


/-- The actual first product projection. -/
def prod.fst (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C) :
    prod X Y ⟶ X := TwoFibreProduct.fst (baseProjection X) (baseProjection Y)

/-- The actual second product projection. -/
def prod.snd (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C) :
    prod X Y ⟶ Y := TwoFibreProduct.snd (baseProjection X) (baseProjection Y)

@[simp] theorem prod.fst.obj
    (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C)
    (a : (prod X Y).total) :
    (toFunctor (prod.fst X Y)).obj a = BasedCategory.PseudoPullback.fstObj a := rfl

@[simp] theorem prod.snd.obj
    (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C)
    (a : (prod X Y).total) :
    (toFunctor (prod.snd X Y)).obj a = BasedCategory.PseudoPullback.sndObj a := rfl

@[simp] theorem prod.fst.map
    (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C)
    {a b : (prod X Y).total} (f : a ⟶ b) :
    (toFunctor (prod.fst X Y)).map f = BasedCategory.PseudoPullback.fstMap f := rfl

@[simp] theorem prod.snd.map
    (X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C)
    {a b : (prod X Y).total} (f : a ⟶ b) :
    (toFunctor (prod.snd X Y)).map f = BasedCategory.PseudoPullback.sndMap f := rfl

variable {X₁ X₂ Y₁ Y₂ : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C}

/-- Two morphisms induce a cone over the base projections of their targets. -/
private noncomputable def prodMap.cone (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    PseudoPullbackCone (baseProjection Y₁) (baseProjection Y₂) where
  pt := prod X₁ X₂
  fst := TwoFibreProduct.fst (baseProjection X₁) (baseProjection X₂) ≫ f₁
  snd := TwoFibreProduct.snd (baseProjection X₁) (baseProjection X₂) ≫ f₂
  iso :=
    (α_ _ _ _) ≪≫
      whiskerLeftIso (TwoFibreProduct.fst (baseProjection X₁) (baseProjection X₂))
        (baseProjection.naturality f₁) ≪≫
      TwoFibreProduct.comparisonIso (baseProjection X₁) (baseProjection X₂) ≪≫
      whiskerLeftIso (TwoFibreProduct.snd (baseProjection X₁) (baseProjection X₂))
        (baseProjection.naturality f₂).symm ≪≫
      (α_ _ _ _).symm

/-- The product of 1-morphisms of categories fibred in groupoids, as a 1-morphism
`prod X₁ X₂ ⟶ prod Y₁ Y₂`. -/
noncomputable def prodMap (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prod X₁ X₂ ⟶ prod Y₁ Y₂ :=
  TwoFibreProduct.lift
    (CategoryTheory.FiberedCategoryOver.Groupoids.TwoULift.prodMap.cone f₁ f₂)

/-- The product 1-morphism commutes with first projections up to the canonical invertible
2-cell. -/
noncomputable def prodMap.fstIso (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prodMap f₁ f₂ ≫ TwoFibreProduct.fst (baseProjection Y₁) (baseProjection Y₂) ≅
      TwoFibreProduct.fst (baseProjection X₁) (baseProjection X₂) ≫ f₁ :=
  TwoFibreProduct.lift.fstIso
    (CategoryTheory.FiberedCategoryOver.Groupoids.TwoULift.prodMap.cone f₁ f₂)

/-- The product 1-morphism commutes with second projections up to the canonical invertible
2-cell. -/
noncomputable def prodMap.sndIso (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    prodMap f₁ f₂ ≫ TwoFibreProduct.snd (baseProjection Y₁) (baseProjection Y₂) ≅
      TwoFibreProduct.snd (baseProjection X₁) (baseProjection X₂) ≫ f₂ :=
  TwoFibreProduct.lift.sndIso
    (CategoryTheory.FiberedCategoryOver.Groupoids.TwoULift.prodMap.cone f₁ f₂)



/-- The literal product map has the prescribed first object component. -/
@[simp] theorem prodMap.obj_fst (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (a : (prod X₁ X₂).total) :
    (toFunctor (prod.fst Y₁ Y₂)).obj ((toFunctor (prodMap f₁ f₂)).obj a) =
      (toFunctor f₁).obj ((toFunctor (prod.fst X₁ X₂)).obj a) := rfl

/-- The literal product map has the prescribed second object component. -/
@[simp] theorem prodMap.obj_snd (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (a : (prod X₁ X₂).total) :
    (toFunctor (prod.snd Y₁ Y₂)).obj ((toFunctor (prodMap f₁ f₂)).obj a) =
      (toFunctor f₂).obj ((toFunctor (prod.snd X₁ X₂)).obj a) := rfl

@[simp] theorem prodMap.map_fst (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    {a b : (prod X₁ X₂).total} (f : a ⟶ b) :
    (toFunctor (prod.fst Y₁ Y₂)).map ((toFunctor (prodMap f₁ f₂)).map f) =
      (toFunctor f₁).map ((toFunctor (prod.fst X₁ X₂)).map f) := rfl

@[simp] theorem prodMap.map_snd (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    {a b : (prod X₁ X₂).total} (f : a ⟶ b) :
    (toFunctor (prod.snd Y₁ Y₂)).map ((toFunctor (prodMap f₁ f₂)).map f) =
      (toFunctor f₂).map ((toFunctor (prod.snd X₁ X₂)).map f) := rfl

end TwoULift

end CategoryTheory.FiberedCategoryOver.Groupoids
