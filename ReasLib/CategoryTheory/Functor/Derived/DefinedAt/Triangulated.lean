module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Localization
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Construction
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

@[expose] public section

/-!
# Triangulated Essential-Constancy Domains

This leaf packages the source notion that a pointwise derived functor is defined at an object:
the localization-indexed diagram is essentially constant.  It provides the triangulated-domain
and two-out-of-three API separately from the weaker existence-only domain, together with the
canonical distinguished triangle on derived values.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits MorphismProperty ObjectProperty Pretriangulated
open scoped ZeroObject

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  {F : D ⥤ D'} {S : MorphismProperty D}

section Stability

variable [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
  [F.CommShift ℤ] [F.IsTriangulated]
  [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]

/-- The right-derived indexing diagram at a zero object is essentially constant. -/
@[stacks 05SC "right-derived source-definedness at zero"]
theorem Functor.RightDerived.DefinedAt.zero : Functor.RightDerived.DefinedAt F S (0 : D) := sorry

/-- The left-derived indexing diagram at a zero object is essentially constant. -/
@[stacks 05SC "left-derived source-definedness at zero"]
theorem Functor.LeftDerived.DefinedAt.zero : Functor.LeftDerived.DefinedAt F S (0 : D) := sorry

end Stability

/-- The objects where the right-derived indexing diagram is essentially constant form a
triangulated object property. -/
@[stacks 05SC "triangulated essential-constancy domain for right-derived values"]
instance Functor.RightDerived.DefinedAt.triangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.RightDerived.DefinedAt.objects F S).IsTriangulated := sorry

/-- The objects where the left-derived indexing diagram is essentially constant form a
triangulated object property. -/
@[stacks 05SC "triangulated essential-constancy domain for left-derived values"]
instance Functor.LeftDerived.DefinedAt.triangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.LeftDerived.DefinedAt.objects F S).IsTriangulated := sorry

/-- The right-derived functor on the essential-constancy domain is triangulated. -/
@[stacks 05SE "right-derived functor on the essential-constancy domain"]
instance Functor.RightDerived.DefinedAt.functor.isTriangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.RightDerived.DefinedAt.functor F S).IsTriangulated := sorry

/-- The left-derived functor on the essential-constancy domain is triangulated. -/
@[stacks 05SE "left-derived functor on the essential-constancy domain"]
instance Functor.LeftDerived.DefinedAt.functor.isTriangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.LeftDerived.DefinedAt.functor F S).IsTriangulated := sorry

/-- The localization factorization of the right-derived functor on the essential-constancy
domain is triangulated. -/
@[stacks 05SE "triangulated right-derived localization factorization"]
instance Functor.RightDerived.DefinedAt.localizationFactorization.isTriangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.RightDerived.DefinedAt.localizationFactorization F S).IsTriangulated := sorry

/-- The localization factorization of the left-derived functor on the essential-constancy
domain is triangulated. -/
@[stacks 05SE "triangulated left-derived localization factorization"]
instance Functor.LeftDerived.DefinedAt.localizationFactorization.isTriangulated
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (Functor.LeftDerived.DefinedAt.localizationFactorization F S).IsTriangulated := sorry

section TwoOutOfThree

/-- Right-derived source-definedness at the first two vertices of a
distinguished triangle implies source-definedness at the third vertex. -/
@[stacks 05SC "right-derived two-out-of-three, third vertex"]
theorem Functor.RightDerived.DefinedAt.Triangle.obj₃
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.RightDerived.DefinedAt F S T.obj₁]
    [Functor.RightDerived.DefinedAt F S T.obj₂] :
    Functor.RightDerived.DefinedAt F S T.obj₃ :=
  (Functor.RightDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₃
    T hT inferInstance inferInstance

/-- Right-derived source-definedness at the last two vertices of a
distinguished triangle implies source-definedness at the first vertex. -/
@[stacks 05SC "right-derived two-out-of-three, first vertex"]
theorem Functor.RightDerived.DefinedAt.Triangle.obj₁
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.RightDerived.DefinedAt F S T.obj₂]
    [Functor.RightDerived.DefinedAt F S T.obj₃] :
    Functor.RightDerived.DefinedAt F S T.obj₁ :=
  (Functor.RightDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₁
    T hT inferInstance inferInstance

/-- Right-derived source-definedness at the first and third vertices of a
distinguished triangle implies source-definedness at the second vertex. -/
@[stacks 05SC "right-derived two-out-of-three, second vertex"]
theorem Functor.RightDerived.DefinedAt.Triangle.obj₂
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.RightDerived.DefinedAt F S T.obj₁]
    [Functor.RightDerived.DefinedAt F S T.obj₃] :
    Functor.RightDerived.DefinedAt F S T.obj₂ :=
  (Functor.RightDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₂
    T hT inferInstance inferInstance

/-- Left-derived source-definedness at the first two vertices of a
distinguished triangle implies source-definedness at the third vertex. -/
@[stacks 05SC "left-derived two-out-of-three, third vertex"]
theorem Functor.LeftDerived.DefinedAt.Triangle.obj₃
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.LeftDerived.DefinedAt F S T.obj₁]
    [Functor.LeftDerived.DefinedAt F S T.obj₂] :
    Functor.LeftDerived.DefinedAt F S T.obj₃ :=
  (Functor.LeftDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₃
    T hT inferInstance inferInstance

/-- Left-derived source-definedness at the last two vertices of a
distinguished triangle implies source-definedness at the first vertex. -/
@[stacks 05SC "left-derived two-out-of-three, first vertex"]
theorem Functor.LeftDerived.DefinedAt.Triangle.obj₁
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.LeftDerived.DefinedAt F S T.obj₂]
    [Functor.LeftDerived.DefinedAt F S T.obj₃] :
    Functor.LeftDerived.DefinedAt F S T.obj₁ :=
  (Functor.LeftDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₁
    T hT inferInstance inferInstance

/-- Left-derived source-definedness at the first and third vertices of a
distinguished triangle implies source-definedness at the second vertex. -/
@[stacks 05SC "left-derived two-out-of-three, second vertex"]
theorem Functor.LeftDerived.DefinedAt.Triangle.obj₂
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    {T : Triangle D} (hT : T ∈ distTriang D)
    [Functor.LeftDerived.DefinedAt F S T.obj₁]
    [Functor.LeftDerived.DefinedAt F S T.obj₃] :
    Functor.LeftDerived.DefinedAt F S T.obj₂ :=
  (Functor.LeftDerived.DefinedAt.objects F S).ext_of_isTriangulatedClosed₂
    T hT inferInstance inferInstance

end TwoOutOfThree

section ValueTriangle

/-- If the right-derived functor is source-defined at all three vertices of a
distinguished triangle, its canonical triangle of pointwise values is distinguished. -/
@[stacks 05SC "distinguished triangle of source-defined right-derived values"]
theorem Functor.RightDerived.DefinedAt.Triangle.valueDistinguished
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    (T : Triangle D) (hT : T ∈ distTriang D)
    [Functor.RightDerived.DefinedAt F S T.obj₁]
    [Functor.RightDerived.DefinedAt F S T.obj₂]
    [Functor.RightDerived.DefinedAt F S T.obj₃] :
    Functor.RightDerived.Value.triangle F S T ∈ distTriang D' := sorry

set_option backward.isDefEq.respectTransparency false in
/-- If the left-derived functor is source-defined at all three vertices of a
distinguished triangle, its canonical triangle of pointwise values is distinguished. -/
@[stacks 05SC "distinguished triangle of source-defined left-derived values"]
theorem Functor.LeftDerived.DefinedAt.Triangle.valueDistinguished
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    (T : Triangle D) (hT : T ∈ distTriang D)
    [Functor.LeftDerived.DefinedAt F S T.obj₁]
    [Functor.LeftDerived.DefinedAt F S T.obj₂]
    [Functor.LeftDerived.DefinedAt F S T.obj₃] :
    Functor.LeftDerived.Value.triangle F S T ∈ distTriang D' := by
  let P := Functor.LeftDerived.DefinedAt.objects F S
  let X₁ : P.FullSubcategory := ⟨T.obj₁, inferInstance⟩
  let X₂ : P.FullSubcategory := ⟨T.obj₂, inferInstance⟩
  let X₃ : P.FullSubcategory := ⟨T.obj₃, inferInstance⟩
  let U : Triangle P.FullSubcategory :=
    Triangle.mk (ObjectProperty.homMk (X := X₁) (Y := X₂) T.mor₁)
      (ObjectProperty.homMk (X := X₂) (Y := X₃) T.mor₂)
      (ObjectProperty.homMk (X := X₃) (Y := X₁⟦(1 : ℤ)⟧)
        (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁))
  have hU : U ∈ distTriang P.FullSubcategory := by
    change P.ι.mapTriangle.obj U ∈ distTriang D
    change Triangle.mk T.mor₁ T.mor₂
      ((T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app X₁) ∈ distTriang D
    rw [Category.assoc, Iso.inv_hom_id_app]
    change Triangle.mk T.mor₁ T.mor₂ (T.mor₃ ≫ 𝟙 (T.obj₁⟦(1 : ℤ)⟧)) ∈ distTriang D
    have hη : Triangle.mk T.mor₁ T.mor₂ T.mor₃ = T := by cases T; rfl
    simpa only [Category.comp_id, hη] using hT
  have h := (Functor.LeftDerived.DefinedAt.functor F S).map_distinguished U hU
  letI : Functor.LeftDerived.DefinedAt F S
      ((shiftFunctor P.FullSubcategory (1 : ℤ) ⋙ P.ι).obj X₁) := (X₁⟦(1 : ℤ)⟧).property
  letI : Functor.LeftDerived.DefinedAt F S
      ((P.ι ⋙ shiftFunctor D (1 : ℤ)).obj X₁) :=
    show Functor.LeftDerived.DefinedAt F S (T.obj₁⟦(1 : ℤ)⟧) from inferInstance
  let Q := Functor.LeftDerived.Definedness.property F S
  let I := Functor.LeftDerived.DefinedAt.Domain.toPointwise F S
  have hs : ((Functor.LeftDerived.DefinedAt.functor F S).commShiftIso (1 : ℤ)).hom.app X₁ =
      Functor.LeftDerived.Value.map F S ((P.ι.commShiftIso (1 : ℤ)).hom.app X₁) ≫
        (Functor.LeftDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom := by
    change ((I ⋙ Functor.LeftDerived.Definedness.functor F S).commShiftIso (1 : ℤ)).hom.app X₁ = _
    rw [Functor.commShiftIso_comp_hom_app,
      Functor.LeftDerived.Definedness.functor.commShiftIso_hom_app]
    change Functor.LeftDerived.Value.map F S
        ((P.ι.commShiftIso (1 : ℤ)).hom.app X₁ ≫
          (Q.ι.commShiftIso (1 : ℤ)).inv.app (I.obj X₁)) ≫
      (Functor.LeftDerived.Value.map F S ((Q.ι.commShiftIso (1 : ℤ)).hom.app (I.obj X₁)) ≫
        (Functor.LeftDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom) = _
    rw [Functor.LeftDerived.Value.map_comp, Category.assoc,
      ← Category.assoc (Functor.LeftDerived.Value.map F S
        ((Q.ι.commShiftIso (1 : ℤ)).inv.app (I.obj X₁)))
        (Functor.LeftDerived.Value.map F S ((Q.ι.commShiftIso (1 : ℤ)).hom.app (I.obj X₁))),
      ← Functor.LeftDerived.Value.map_comp, Iso.inv_hom_id_app,
      Functor.LeftDerived.Value.map_id, Category.id_comp]
  change Triangle.mk (Functor.LeftDerived.Value.map F S T.mor₁)
      (Functor.LeftDerived.Value.map F S T.mor₂)
      (Functor.LeftDerived.Value.map F S
        (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁) ≫
          ((Functor.LeftDerived.DefinedAt.functor F S).commShiftIso (1 : ℤ)).hom.app X₁) ∈
        distTriang D' at h
  rw [hs, Functor.LeftDerived.Value.map_comp, Category.assoc,
    ← Category.assoc (Functor.LeftDerived.Value.map F S
      ((P.ι.commShiftIso (1 : ℤ)).inv.app X₁))
      (Functor.LeftDerived.Value.map F S ((P.ι.commShiftIso (1 : ℤ)).hom.app X₁)),
    ← Functor.LeftDerived.Value.map_comp, Iso.inv_hom_id_app,
    Functor.LeftDerived.Value.map_id, Category.id_comp] at h
  exact h


end ValueTriangle


end CategoryTheory
