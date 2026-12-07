module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Preservation of Sequential Homotopy Limits

A triangulated functor which preserves countable products carries a Milnor
triangle presentation to one for the mapped sequential system.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.HomotopyLimit

variable {D : Type u₁} [Category.{v₁} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {E : Type u₂} [Category.{v₂} E] [Limits.HasZeroObject E] [Preadditive E]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

namespace Presentation

set_option backward.isDefEq.respectTransparency false

open SequentialInverseSystem.Milnor Opposite

variable {K : SequentialInverseSystem D} {X : D}

/-- The mapped product retains exactly the images of the supplied projections. -/
noncomputable def mapProduct (P : Presentation K X) (F : D ⥤ E)
    [PreservesLimit (Discrete.functor K.family) F] :
    LimitCone (Discrete.functor (SequentialInverseSystem.family (K ⋙ F))) where
  cone := Fan.mk (F.obj P.product.cone.pt) (fun n ↦ F.map (P.projection n))
  isLimit := isLimitFanMkObjOfIsLimit F K.family (fun n ↦ P.projection n)
    (IsLimit.ofIsoLimit P.product.isLimit
      (Cone.ext (Iso.refl _) (by rintro ⟨n⟩; exact (Category.id_comp _).symm)))

/-- Mapping the explicit product cone maps each of its projections. -/
@[simp]
theorem mapProduct_projection (P : Presentation K X) (F : D ⥤ E)
    [PreservesLimit (Discrete.functor K.family) F] (n : ℕ) :
    ProductCone.projection (P.mapProduct F) n = F.map (P.projection n) := rfl

/-- An additive functor preserving this product maps its specified Milnor difference. -/
theorem mapProduct_difference (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [PreservesLimit (Discrete.functor K.family) F] :
    ProductCone.difference (K ⋙ F) (P.mapProduct F) =
      F.map (ProductCone.difference K P.product) := by
  apply (P.mapProduct F).isLimit.hom_ext
  rintro ⟨n⟩
  change _ ≫ ProductCone.projection (P.mapProduct F) n =
    _ ≫ ProductCone.projection (P.mapProduct F) n
  rw [ProductCone.difference_comp_projection]
  change F.map (P.projection n) -
    F.map (P.projection (n + 1)) ≫ F.map (K.transitionMap (Nat.le_succ n)) =
      F.map (ProductCone.difference K P.product) ≫ F.map (P.projection n)
  rw [← F.map_comp, ← F.map_sub, ← F.map_comp]
  exact congrArg F.map (ProductCone.difference_comp_projection K P.product n).symm

/-- The image Milnor triangle is distinguished with the original first arrow mapped by `F`. -/
theorem map_distinguished (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    Triangle.mk (F.map P.ι) (ProductCone.difference (K ⋙ F) (P.mapProduct F))
      (F.map P.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app X) ∈
        distTriang E := by
  rw [mapProduct_difference]
  exact F.map_distinguished P.triangle P.distinguished

/-- Map a supplied Milnor presentation, retaining its mapped product and first arrow.
Only preservation of the product of this particular tower is required. -/
noncomputable def map (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    Presentation (K ⋙ F) (F.obj X) where
  product := P.mapProduct F
  ι := F.map P.ι
  connecting := F.map P.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app X
  distinguished := P.map_distinguished F

/-- The first arrow is the image of the supplied first arrow. -/
@[simp]
theorem map_ι (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    (P.map F).ι = F.map P.ι := rfl

/-- The mapped presentation stores the explicit mapped product. -/
@[simp]
theorem map_product (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    (P.map F).product = P.mapProduct F := rfl

/-- Product projections in the mapped presentation are the mapped original projections. -/
@[simp]
theorem map_projection (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] (n : ℕ) :
    (P.map F).projection n = F.map (P.projection n) := rfl

/-- The connecting arrow is mapped using the specified shift comparison of `F`. -/
@[simp]
theorem map_connecting (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    (P.map F).connecting =
      F.map P.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app X := rfl

/-- Every stage projection is the image of the original stage projection. -/
@[simp]
theorem map_stageProjection (P : Presentation K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] (n : ℕ) :
    (P.map F).stageProjection n = F.map (P.stageProjection n) := by
  exact (F.map_comp P.ι (P.projection n)).symm

end Presentation

namespace IsOf

/-- Stacks 08TC: a triangulated functor preserves a specified sequential homotopy limit as soon
as it preserves the product of that particular tower.  This is the family-level interface used
when global preservation of all countable products would be unnecessarily strong. -/
@[stacks 08TC "homotopy limit under a functor preserving the specified product"]
theorem mapOfPreservesProduct {K : SequentialInverseSystem D} {X : D}
    (h : HomotopyLimit.IsOf K X) (F : D ⥤ E)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimit (Discrete.functor K.family) F] :
    HomotopyLimit.IsOf (K ⋙ F) (F.obj X) := by
  obtain ⟨P⟩ := h.nonemptyPresentation
  exact (P.map F).isOf

/-- Stacks 08TC: a triangulated functor preserving countable products preserves sequential
homotopy limits. -/
@[stacks 08TC]
theorem map {K : SequentialInverseSystem D} {X : D} (h : HomotopyLimit.IsOf K X)
    (F : D ⥤ E) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesLimitsOfShape (Discrete ℕ) F] :
    HomotopyLimit.IsOf (K ⋙ F) (F.obj X) :=
  h.mapOfPreservesProduct F

end IsOf

end CategoryTheory.HomotopyLimit
