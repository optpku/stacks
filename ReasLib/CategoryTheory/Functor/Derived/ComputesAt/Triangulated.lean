module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Iso
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Right
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangulated Closure for Computing Pointwise Derived Values

This leaf makes the object properties of points computing pointwise derived values available to
the standard triangulated-subcategory API.  It is deliberately stated for an arbitrary
shift-compatible localization class, rather than for a particular derived-category presentation.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits MorphismProperty ObjectProperty Pretriangulated

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  {F : D ⥤ D'} {S : MorphismProperty D}
  [S.ContainsIdentities]

/-- Stacks 05SZ: points computing a pointwise right-derived value are closed under the third
vertex of a distinguished triangle. -/
@[stacks 05SZ]
instance RightDerived.ComputesAt.triangulatedClosed₃
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₃ (RightDerived.ComputesAt.objects F S) := by
  apply IsTriangulatedClosed₃.mk'
  intro T hT h₁ h₂
  letI : RightDerived.ComputesAt F S T.obj₁ := h₁
  letI : RightDerived.ComputesAt F S T.obj₂ := h₂
  letI : RightDerived.DefinedAt F S T.obj₃ :=
    Functor.RightDerived.DefinedAt.Triangle.obj₃ (F := F) (S := S) hT
  let φ : F.mapTriangle.obj T ⟶ Functor.RightDerived.Value.triangle F S T :=
    { hom₁ := RightDerived.Value.ι F S (𝟙 T.obj₁) (S.id_mem T.obj₁)
      hom₂ := RightDerived.Value.ι F S (𝟙 T.obj₂) (S.id_mem T.obj₂)
      hom₃ := RightDerived.Value.ι F S (𝟙 T.obj₃) (S.id_mem T.obj₃)
      comm₁ := by
        change F.map T.mor₁ ≫ RightDerived.Value.ι F S (𝟙 T.obj₂) (S.id_mem T.obj₂) =
          RightDerived.Value.ι F S (𝟙 T.obj₁) (S.id_mem T.obj₁) ≫
            RightDerived.Value.map F S T.mor₁
        exact (Functor.RightDerived.Value.ι_map_of_square F S T.mor₁ (𝟙 T.obj₁)
          (𝟙 T.obj₂) (S.id_mem T.obj₁) (S.id_mem T.obj₂) T.mor₁ ⟨by simp⟩).symm
      comm₂ := by
        change F.map T.mor₂ ≫ RightDerived.Value.ι F S (𝟙 T.obj₃) (S.id_mem T.obj₃) =
          RightDerived.Value.ι F S (𝟙 T.obj₂) (S.id_mem T.obj₂) ≫
            RightDerived.Value.map F S T.mor₂
        exact (Functor.RightDerived.Value.ι_map_of_square F S T.mor₂ (𝟙 T.obj₂)
          (𝟙 T.obj₃) (S.id_mem T.obj₂) (S.id_mem T.obj₃) T.mor₂ ⟨by simp⟩).symm
      comm₃ := by
        change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
            (shiftFunctor D' (1 : ℤ)).map
              (RightDerived.Value.ι F S (𝟙 T.obj₁) (S.id_mem T.obj₁)) =
          RightDerived.Value.ι F S (𝟙 T.obj₃) (S.id_mem T.obj₃) ≫
            (RightDerived.Value.map F S T.mor₃ ≫
              (RightDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom)
        calc
          _ = F.map T.mor₃ ≫
              ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫
                (shiftFunctor D' (1 : ℤ)).map
                  (RightDerived.Value.ι F S (𝟙 T.obj₁) (S.id_mem T.obj₁))) := by simp [Category.assoc]
          _ = F.map T.mor₃ ≫
              (RightDerived.Value.ι F S (𝟙 (T.obj₁⟦(1 : ℤ)⟧))
                (S.id_mem (T.obj₁⟦(1 : ℤ)⟧)) ≫
                (RightDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom) := by
            exact congrArg (fun k => F.map T.mor₃ ≫ k)
              (RightDerived.Value.Shift.valueIso_hom_comp_idLeg F S T.obj₁ (1 : ℤ)).symm
          _ = (F.map T.mor₃ ≫
              RightDerived.Value.ι F S (𝟙 (T.obj₁⟦(1 : ℤ)⟧))
                (S.id_mem (T.obj₁⟦(1 : ℤ)⟧))) ≫
              (RightDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom := by simp [Category.assoc]
          _ = (RightDerived.Value.ι F S (𝟙 T.obj₃) (S.id_mem T.obj₃) ≫
              RightDerived.Value.map F S T.mor₃) ≫
              (RightDerived.Value.Shift.valueIso F S T.obj₁ (1 : ℤ)).hom := by
            rw [Functor.RightDerived.Value.ι_map_of_square F S T.mor₃ (𝟙 T.obj₃)
              (𝟙 (T.obj₁⟦(1 : ℤ)⟧)) (S.id_mem T.obj₃)
              (S.id_mem (T.obj₁⟦(1 : ℤ)⟧)) T.mor₃ ⟨by simp⟩]
          _ = _ := by simp [Category.assoc] }
  have hφ₃ : IsIso φ.hom₃ := by
    apply Pretriangulated.isIso₃_of_isIso₁₂ φ
      (F.map_distinguished T hT)
      (Functor.RightDerived.DefinedAt.Triangle.valueDistinguished (F := F) (S := S) T hT)
    · exact h₁.isIso_valueLeg
    · exact h₂.isIso_valueLeg
  change IsIso (RightDerived.Value.ι F S (𝟙 T.obj₃) (S.id_mem T.obj₃)) at hφ₃
  exact { isIso_valueLeg := hφ₃ }

/-- Stacks 05SZ: points computing a pointwise left-derived value are closed under the third
vertex of a distinguished triangle. -/
@[stacks 05SZ]
instance LeftDerived.ComputesAt.triangulatedClosed₃
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₃ (LeftDerived.ComputesAt.objects F S) := sorry

/-- Points computing a pointwise right-derived value are closed under the second vertex of a
distinguished triangle. -/
@[stacks 05SZ "right-derived second-vertex closure"]
instance RightDerived.ComputesAt.triangulatedClosed₂
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₂ (RightDerived.ComputesAt.objects F S) :=
  ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

/-- Points computing a pointwise left-derived value are closed under the second vertex of a
distinguished triangle. -/
@[stacks 05SZ "left-derived second-vertex closure"]
instance LeftDerived.ComputesAt.triangulatedClosed₂
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₂ (LeftDerived.ComputesAt.objects F S) :=
  ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

/-- Points computing a pointwise right-derived value are closed under the first vertex of a
distinguished triangle. -/
@[stacks 05SZ "right-derived first-vertex closure"]
instance RightDerived.ComputesAt.triangulatedClosed₁
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₁ (RightDerived.ComputesAt.objects F S) where
  ext₁' T hT h₂ h₃ :=
    (RightDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₂'
      _ (inv_rot_of_distTriang _ hT)
      ((RightDerived.ComputesAt.objects F S).le_shift _ _ h₃) h₂

/-- Points computing a pointwise left-derived value are closed under the first vertex of a
distinguished triangle. -/
@[stacks 05SZ "left-derived first-vertex closure"]
instance LeftDerived.ComputesAt.triangulatedClosed₁
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D'] :
    IsTriangulatedClosed₁ (LeftDerived.ComputesAt.objects F S) where
  ext₁' T hT h₂ h₃ :=
    (LeftDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₂'
      _ (inv_rot_of_distTriang _ hT)
      ((LeftDerived.ComputesAt.objects F S).le_shift _ _ h₃) h₂

/-- If the last two vertices of a distinguished triangle compute the pointwise right-derived
value, then so does the first vertex. -/
@[stacks 05SZ "right-derived two-out-of-three, first vertex"]
theorem RightDerived.ComputesAt.obj₁_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₂ : RightDerived.ComputesAt F S T.obj₂)
    (h₃ : RightDerived.ComputesAt F S T.obj₃) :
    RightDerived.ComputesAt F S T.obj₁ :=
  (RightDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- If the first and third vertices of a distinguished triangle compute the pointwise
right-derived value, then so does the second vertex. -/
@[stacks 05SZ "right-derived two-out-of-three, second vertex"]
theorem RightDerived.ComputesAt.obj₂_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : RightDerived.ComputesAt F S T.obj₁)
    (h₃ : RightDerived.ComputesAt F S T.obj₃) :
    RightDerived.ComputesAt F S T.obj₂ :=
  (RightDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₂ T hT h₁ h₃

/-- If the last two vertices of a distinguished triangle compute the pointwise left-derived
value, then so does the first vertex. -/
@[stacks 05SZ "left-derived two-out-of-three, first vertex"]
theorem LeftDerived.ComputesAt.obj₁_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₂ : LeftDerived.ComputesAt F S T.obj₂)
    (h₃ : LeftDerived.ComputesAt F S T.obj₃) :
    LeftDerived.ComputesAt F S T.obj₁ :=
  (LeftDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- If the first and third vertices of a distinguished triangle compute the pointwise
left-derived value, then so does the second vertex. -/
@[stacks 05SZ "left-derived two-out-of-three, second vertex"]
theorem LeftDerived.ComputesAt.obj₂_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : LeftDerived.ComputesAt F S T.obj₁)
    (h₃ : LeftDerived.ComputesAt F S T.obj₃) :
    LeftDerived.ComputesAt F S T.obj₂ :=
  (LeftDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₂ T hT h₁ h₃

/-- Stacks 05SZ: if the first two vertices of a distinguished triangle compute the pointwise
right-derived value, then so does the third vertex. -/
@[stacks 05SZ]
theorem RightDerived.ComputesAt.obj₃_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : RightDerived.ComputesAt F S T.obj₁)
    (h₂ : RightDerived.ComputesAt F S T.obj₂) :
    RightDerived.ComputesAt F S T.obj₃ :=
  (RightDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- Stacks 05SZ: if the first two vertices of a distinguished triangle compute the pointwise
left-derived value, then so does the third vertex. -/
@[stacks 05SZ]
theorem LeftDerived.ComputesAt.obj₃_of_triangle
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation]
    [F.CommShift ℤ] [F.IsTriangulated]
    [CategoryTheory.IsTriangulated D']
    (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : LeftDerived.ComputesAt F S T.obj₁)
    (h₂ : LeftDerived.ComputesAt F S T.obj₂) :
    LeftDerived.ComputesAt F S T.obj₃ :=
  (LeftDerived.ComputesAt.objects F S).ext_of_isTriangulatedClosed₃ T hT h₁ h₂

end CategoryTheory.Functor
