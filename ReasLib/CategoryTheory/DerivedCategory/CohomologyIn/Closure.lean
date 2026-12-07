module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.ObjectProperty.Retract.InverseImage
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closure Properties of Cohomology-In Subcategories

This leaf contains the closure results that need more than the elementary degreewise membership
API: retract stability and the weak-Serre triangulated structure.  Colimit closure is isolated in
`CohomologyIn.Colimits`.
-/

noncomputable section

universe w u v

open CategoryTheory

namespace CategoryTheory

open Limits ObjectProperty

open scoped ZeroObject

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace DerivedCategory.CohomologyIn

/-- Retract stability of the coefficient property implies retract stability of the associated
cohomology-in property. -/
@[stacks 06UQ "retract-stable cohomology-in construction"]
instance stableUnderRetractsOf (P : ObjectProperty A)
    [P.IsStableUnderRetracts] :
    (DerivedCategory.cohomologyIn P).IsStableUnderRetracts := sorry

/-- The cohomology-in property of a weak Serre class is triangulated. -/
@[stacks 06UQ "triangulated weak-Serre cohomology-in subcategory"]
instance triangulated (P : ObjectProperty A) [IsWeakSerreClass P] :
    (DerivedCategory.cohomologyIn P).IsTriangulated := by
  -- Derive the two elementary closure properties directly from the five-term criterion,
  -- without relying on the admitted closure instances for weak Serre classes.
  letI : P.IsClosedUnderIsomorphisms := ⟨by
    intro X Y e hX
    let S := ComposableArrows.mk₄ (0 : X ⟶ X) e.hom (0 : Y ⟶ X) (𝟙 X)
    have hS : S.Exact := by
      apply ComposableArrows.exact_of_δ₀
      · exact ((ShortComplex.mk (0 : X ⟶ X) e.hom (by simp)).exact_iff_mono rfl).2
          inferInstance |>.exact_toComposableArrows
      · apply ComposableArrows.exact_of_δ₀
        · exact ((ShortComplex.mk e.hom (0 : Y ⟶ X) (by simp)).exact_iff_epi rfl).2
            inferInstance |>.exact_toComposableArrows
        · exact ((ShortComplex.mk (0 : Y ⟶ X) (𝟙 X) (by simp)).exact_iff_mono rfl).2
            inferInstance |>.exact_toComposableArrows
    exact IsWeakSerreClass.prop_X₂_of_exact₄ hS hX hX hX hX⟩
  letI : P.ContainsZero := ⟨by
    obtain ⟨X, hX⟩ := P.exists_prop_of_nonempty
    let S := ComposableArrows.mk₄ (𝟙 X) (0 : X ⟶ 0) (0 : 0 ⟶ X) (𝟙 X)
    have hS : S.Exact := by
      apply ComposableArrows.exact_of_δ₀
      · exact ((ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)).exact_iff_epi rfl).2
          inferInstance |>.exact_toComposableArrows
      · apply ComposableArrows.exact_of_δ₀
        · exact ((ShortComplex.mk (0 : X ⟶ 0) (0 : 0 ⟶ X) (by simp)).exact_of_isZero_X₂
            (isZero_zero A)).exact_toComposableArrows
        · exact ((ShortComplex.mk (0 : 0 ⟶ X) (𝟙 X) (by simp)).exact_iff_mono rfl).2
            inferInstance |>.exact_toComposableArrows
    exact ⟨0, isZero_zero A, IsWeakSerreClass.prop_X₂_of_exact₄ hS hX hX hX hX⟩⟩
  refine { toContainsZero := containsZero P
           toIsStableUnderShift := stableUnderShift P
           toIsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' ?_ }
  intro T hT h₁ h₃ n
  -- Hⁿ⁻¹(X₃) → Hⁿ(X₁) → Hⁿ(X₂) → Hⁿ(X₃) → Hⁿ⁺¹(X₁).
  let S := ComposableArrows.mk₄
    (DerivedCategory.HomologySequence.δ T (n - 1) n (by omega))
    ((DerivedCategory.homologyFunctor A n).map T.mor₁)
    ((DerivedCategory.homologyFunctor A n).map T.mor₂)
    (DerivedCategory.HomologySequence.δ T n (n + 1) rfl)
  have hS : S.Exact := by
    apply ComposableArrows.exact_of_δ₀
    · exact (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n
        (by omega)).exact_toComposableArrows
    · apply ComposableArrows.exact_of_δ₀
      · exact (DerivedCategory.HomologySequence.exact₂ T hT n).exact_toComposableArrows
      · exact (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1)
          rfl).exact_toComposableArrows
  exact IsWeakSerreClass.prop_X₂_of_exact₄ hS (h₃ (n - 1)) (h₁ n) (h₃ n) (h₁ (n + 1))

end DerivedCategory.CohomologyIn

end CategoryTheory
