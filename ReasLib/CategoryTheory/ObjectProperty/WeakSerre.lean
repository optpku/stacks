module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak Serre Classes

A weak Serre subcategory of an abelian category is a nonempty full subcategory satisfying the
four-out-of-five exactness criterion: in every exact sequence `A₀ → A₁ → A₂ → A₃ → A₄`,
membership of A₀, A₁, A₃, A₄ forces membership of A₂.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A weak Serre subcategory is a nonempty full subcategory such that in every exact sequence
`A₀ ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ A₄`, membership of `A₀`, `A₁`, `A₃`, and `A₄` forces membership of
`A₂`. -/
@[stacks 02MO]
class IsWeakSerreClass (P : ObjectProperty A) : Prop extends P.Nonempty where
  prop_X₂_of_exact₄ {S : ComposableArrows A 4} (hS : S.Exact)
      (h₀ : P (S.obj 0)) (h₁ : P (S.obj 1)) (h₃ : P (S.obj 3)) (h₄ : P (S.obj 4)) :
      P (S.obj 2)

private theorem weakSerre_prop_of_isZero (P : ObjectProperty A) [IsWeakSerreClass P]
    {Z : A} (hZ : IsZero Z) : P Z := by
  obtain ⟨X, hX⟩ := P.exists_prop_of_nonempty
  let S := ComposableArrows.mk₄ (𝟙 X) (0 : X ⟶ Z) (0 : Z ⟶ X) (𝟙 X)
  have hS : S.Exact := by
    apply ComposableArrows.exact_of_δ₀
    · exact ((ShortComplex.mk (𝟙 X) (0 : X ⟶ Z) (by simp)).exact_iff_epi rfl).2
        inferInstance |>.exact_toComposableArrows
    · apply ComposableArrows.exact_of_δ₀
      · exact ((ShortComplex.mk (0 : X ⟶ Z) (0 : Z ⟶ X) (by simp)).exact_of_isZero_X₂
          hZ).exact_toComposableArrows
      · exact ((ShortComplex.mk (0 : Z ⟶ X) (𝟙 X) (by simp)).exact_iff_mono rfl).2
          inferInstance |>.exact_toComposableArrows
  exact IsWeakSerreClass.prop_X₂_of_exact₄ hS hX hX hX hX

variable (P : ObjectProperty A)

/-- The canonical closure-based Serre-class structure is equivalent to closure of the middle
object in every exact short complex. -/
@[stacks 02MP]
theorem isSerreClass_iff_exact :
    P.IsSerreClass ↔
      P.Nonempty ∧
        ∀ (S : ShortComplex A), S.Exact → P S.X₁ → P S.X₃ → P S.X₂ := by
  constructor
  · intro hP
    exact ⟨inferInstance, fun S hS h₁ h₃ ↦ P.prop_X₂_of_exact hS h₁ h₃⟩
  · rintro ⟨hP, h⟩
    obtain ⟨X, hX⟩ := P.exists_prop_of_nonempty
    have h₀ : P 0 := h (ShortComplex.mk (0 : X ⟶ 0) (0 : 0 ⟶ X) (by simp))
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero A)) hX hX
    refine { toContainsZero := ⟨⟨0, isZero_zero A, h₀⟩⟩
             toIsClosedUnderSubobjects := ?_
             toIsClosedUnderQuotients := ?_
             toIsClosedUnderExtensions := ?_ }
    · refine ⟨?_⟩
      intro Y Z f hf hZ
      exact h (ShortComplex.mk (0 : 0 ⟶ Y) f (by simp))
        (((ShortComplex.mk (0 : 0 ⟶ Y) f (by simp)).exact_iff_mono rfl).2 hf) h₀ hZ
    · refine ⟨?_⟩
      intro Y Z f hf hY
      exact h (ShortComplex.mk f (0 : Z ⟶ 0) (by simp))
        (((ShortComplex.mk f (0 : Z ⟶ 0) (by simp)).exact_iff_epi rfl).2 hf) hY h₀
    · exact ⟨fun hS h₁ h₃ ↦ h _ hS.exact h₁ h₃⟩

/-- The smallest weak Serre object property containing `P`. -/
def weakSerreClosure : ObjectProperty A :=
  sInf {Q : ObjectProperty A | IsWeakSerreClass Q ∧ P ≤ Q}

/-- Every generator belongs to its weak Serre closure. -/
theorem le_weakSerreClosure : P ≤ weakSerreClosure P := by
  apply le_sInf
  intro Q hQ
  exact hQ.2

namespace weakSerreClosure

/-- The weak Serre closure is itself a weak Serre class. -/
instance isWeakSerre : IsWeakSerreClass (weakSerreClosure P) where
  exists_prop := by
    refine ⟨0, ?_⟩
    simp only [weakSerreClosure, sInf_apply, iInf_Prop_eq]
    intro Q
    letI := Q.property.1
    exact weakSerre_prop_of_isZero Q.val (isZero_zero A)
  prop_X₂_of_exact₄ {S} hS h₀ h₁ h₃ h₄ := by
    simp only [weakSerreClosure, sInf_apply, iInf_Prop_eq] at h₀ h₁ h₃ h₄ ⊢
    intro Q
    letI := Q.property.1
    exact IsWeakSerreClass.prop_X₂_of_exact₄ hS (h₀ Q) (h₁ Q) (h₃ Q) (h₄ Q)

end weakSerreClosure

/-- The weak Serre closure is contained in every weak Serre class containing the generators. -/
theorem weakSerreClosure_le (Q : ObjectProperty A) [IsWeakSerreClass Q] (hPQ : P ≤ Q) :
    weakSerreClosure P ≤ Q :=
  sInf_le ⟨inferInstance, hPQ⟩

namespace IsClosedUnderExtensions

/-- Closure under extensions together with a zero object implies closure under isomorphisms. -/
theorem closedUnderIsomorphisms [P.ContainsZero] [P.IsClosedUnderExtensions] :
    P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    let S := ShortComplex.mk (0 : Z ⟶ Y) e.inv (by simp)
    have hS : S.ShortExact :=
      { exact := (S.exact_iff_mono rfl).2 inferInstance
        mono_f := hZ.mono _ }
    exact P.prop_X₂_of_shortExact hS hPZ hX

end IsClosedUnderExtensions

namespace IsWeakSerreClass

/-- A weak Serre class contains a zero object. -/
instance containsZero [IsWeakSerreClass P] : P.ContainsZero where
  exists_zero := ⟨0, isZero_zero A, weakSerre_prop_of_isZero P (isZero_zero A)⟩

/-- A weak Serre class is closed under kernels. -/
instance closedUnderKernels [IsWeakSerreClass P] :
    P.IsClosedUnderKernels where
  kernels_le := by
    intro _ ⟨f, k, hk, hf⟩
    let S := ComposableArrows.mk₄ (𝟙 (0 : A)) (0 : 0 ⟶ k.pt) k.ι f
    have hS : S.Exact := by
      apply ComposableArrows.exact_of_δ₀
      · exact ((ShortComplex.mk (𝟙 (0 : A)) (0 : 0 ⟶ k.pt) (by simp)).exact_iff_epi rfl).2
          inferInstance |>.exact_toComposableArrows
      · apply ComposableArrows.exact_of_δ₀
        · have := Fork.IsLimit.mono hk
          exact ((ShortComplex.mk (0 : 0 ⟶ k.pt) k.ι (by simp)).exact_iff_mono rfl).2
            inferInstance |>.exact_toComposableArrows
        · exact (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk k.ι f k.condition)
            (hk.ofIsoLimit (Limits.isoOfι k))).exact_toComposableArrows
    exact IsWeakSerreClass.prop_X₂_of_exact₄ hS
      (weakSerre_prop_of_isZero P (isZero_zero A))
      (weakSerre_prop_of_isZero P (isZero_zero A)) hf.1 hf.2

/-- A weak Serre class is closed under cokernels. -/
instance closedUnderCokernels [IsWeakSerreClass P] :
    P.IsClosedUnderCokernels where
  cokernels_le := by
    intro _ ⟨f, k, hk, hf⟩
    let S := ComposableArrows.mk₄ f k.π (0 : k.pt ⟶ 0) (𝟙 (0 : A))
    have hS : S.Exact := by
      apply ComposableArrows.exact_of_δ₀
      · exact (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk f k.π k.condition)
          (hk.ofIsoColimit (Limits.isoOfπ k))).exact_toComposableArrows
      · apply ComposableArrows.exact_of_δ₀
        · have := Cofork.IsColimit.epi hk
          exact ((ShortComplex.mk k.π (0 : k.pt ⟶ 0) (by simp)).exact_iff_epi rfl).2
            inferInstance |>.exact_toComposableArrows
        · exact ((ShortComplex.mk (0 : k.pt ⟶ 0) (𝟙 (0 : A)) (by simp)).exact_iff_mono rfl).2
            inferInstance |>.exact_toComposableArrows
    exact IsWeakSerreClass.prop_X₂_of_exact₄ hS hf.1 hf.2
      (weakSerre_prop_of_isZero P (isZero_zero A))
      (weakSerre_prop_of_isZero P (isZero_zero A))

/-- A weak Serre class is closed under extensions. -/
instance closedUnderExtensions [IsWeakSerreClass P] :
    P.IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    let T := ComposableArrows.mk₄ (0 : 0 ⟶ S.X₁) S.f S.g (0 : S.X₃ ⟶ 0)
    have hT : T.Exact := by
      apply ComposableArrows.exact_of_δ₀
      · exact ((ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f (by simp)).exact_iff_mono rfl).2
          hS.mono_f |>.exact_toComposableArrows
      · apply ComposableArrows.exact_of_δ₀
        · exact hS.exact.exact_toComposableArrows
        · exact ((ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) (by simp)).exact_iff_epi rfl).2
            hS.epi_g |>.exact_toComposableArrows
    exact IsWeakSerreClass.prop_X₂_of_exact₄ hT
      (weakSerre_prop_of_isZero P (isZero_zero A)) h₁ h₃
      (weakSerre_prop_of_isZero P (isZero_zero A))

/-- A weak Serre class is closed under isomorphisms. -/
instance closedUnderIsomorphisms [IsWeakSerreClass P] :
    P.IsClosedUnderIsomorphisms :=
  IsClosedUnderExtensions.closedUnderIsomorphisms P

/-- A weak Serre class is stable under retracts. -/
@[stacks 06UQ "retract stability of weak Serre subcategories"]
instance stableUnderRetracts [IsWeakSerreClass P] :
    P.IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    let f : Y ⟶ Y := 𝟙 Y - r.r ≫ r.i
    have w : r.i ≫ f = 0 := by simp [f]
    have hk : IsLimit (KernelFork.ofι r.i w) := by
      apply KernelFork.IsLimit.ofι _ _ (fun t _ ↦ t ≫ r.r)
      · intro T t ht
        have h : t = t ≫ r.r ≫ r.i := by
          simpa [f, Preadditive.comp_sub, sub_eq_zero, Category.assoc] using ht
        simpa only [Category.assoc] using h.symm
      · intro T t ht m hm
        simpa using congrArg (fun a ↦ a ≫ r.r) hm
    exact P.prop_of_isLimit_kernelFork hk hY hY

/-- A weak Serre class is closed under binary products. -/
instance closedUnderBinaryProducts [IsWeakSerreClass P] :
    P.IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  intro Z hZ
  obtain ⟨F, hF⟩ := hZ
  let X := F.obj ⟨WalkingPair.left⟩
  let Y := F.obj ⟨WalkingPair.right⟩
  have hXY : P (X ⨯ Y) := P.prop_of_iso (biprod.isoProd X Y)
    (P.prop_biprod (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩))
  exact P.prop_of_iso (HasLimit.isoOfNatIso (diagramIsoPair F)).symm hXY

/-- A weak Serre class is closed under finite products. -/
instance closedUnderFiniteProducts [IsWeakSerreClass P] :
    P.IsClosedUnderFiniteProducts :=
  IsClosedUnderFiniteProducts.mk'

/-- In a short exact sequence, if the left and right terms belong to a weak Serre class, then
so does the middle term. -/
@[stacks 01BY "(4), middle term"]
theorem prop_X₂_of_shortExact [IsWeakSerreClass P] {S : ShortComplex A}
    (hS : S.ShortExact) (h₁ : P S.X₁) (h₃ : P S.X₃) : P S.X₂ :=
  P.prop_X₂_of_shortExact hS h₁ h₃

/-- In a short exact sequence, if the middle and right terms belong to a weak Serre class,
then so does the left term. -/
@[stacks 01BY "(4), left term"]
theorem prop_X₁_of_shortExact [IsWeakSerreClass P] {S : ShortComplex A}
    (hS : S.ShortExact) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁ :=
  P.prop_of_isLimit_kernelFork hS.fIsKernel h₂ h₃

/-- In a short exact sequence, if the left and middle terms belong to a weak Serre class,
then so does the right term. -/
@[stacks 01BY "(4), right term"]
theorem prop_X₃_of_shortExact [IsWeakSerreClass P] {S : ShortComplex A}
    (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  P.prop_of_isColimit_cokernelCofork hS.gIsCokernel h₁ h₂

/-- The closure-package characterization: a nonempty subcategory closed under kernels,
cokernels, and extensions is a weak Serre subcategory. -/
@[stacks 02MO]
theorem ofClosure [P.ContainsZero] [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] :
    IsWeakSerreClass P := by
  letI := IsClosedUnderExtensions.closedUnderIsomorphisms P
  refine { toNonempty := inferInstance, prop_X₂_of_exact₄ := ?_ }
  intro S hS h₀ h₁ h₃ h₄
  have hL : P (Abelian.image (S.map' 1 2)) :=
    P.prop_of_iso (Abelian.coimageIsoImage (S.map' 1 2))
      (P.prop_of_isColimit_cokernelCofork (f := S.map' 0 1)
        (hS.exact 0).isColimitCoimage h₀ h₁)
  have hR : P (Abelian.coimage (S.map' 2 3)) :=
    P.prop_of_iso (Abelian.coimageIsoImage (S.map' 2 3)).symm
      (P.prop_of_isLimit_kernelFork (f := S.map' 3 4)
        (hS.exact 2).isLimitImage h₃ h₄)
  let T := ShortComplex.mk (Abelian.image.ι (S.map' 1 2)) (S.map' 2 3)
    (Abelian.image_ι_comp_eq_zero (hS.toIsComplex.zero 1))
  have hT : T.Exact := ((hS.sc 1).exact_iff_exact_image_ι).1 (hS.exact 1)
  exact P.prop_X₂_of_shortExact
    { exact := (T.exact_iff_exact_coimage_π).1 hT } hL hR

/-- Every Serre class is a weak Serre class. -/
instance ofIsSerreClass [P.IsSerreClass] : IsWeakSerreClass P :=
  ofClosure P

namespace Inclusion

/-- The inclusion of a weak Serre full subcategory into its ambient abelian category is exact. -/
@[stacks 0754 "exact inclusion of a weak Serre subcategory"]
theorem isExact [IsWeakSerreClass P] :
    exactFunctor P.FullSubcategory A P.ι := by
  haveI : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) P.ι := fun {_ _} f ↦ P.preservesKernels_ι f
  haveI : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) P.ι := fun {_ _} f ↦ P.preservesCokernels_ι f
  exact ⟨Functor.preservesFiniteLimits_of_preservesKernels P.ι,
    Functor.preservesFiniteColimits_of_preservesCokernels P.ι⟩

/-- The inclusion of a weak Serre full subcategory preserves finite limits. -/
instance preservesFiniteLimits [IsWeakSerreClass P] :
    PreservesFiniteLimits P.ι :=
  (isExact P).1

/-- The inclusion of a weak Serre full subcategory preserves finite colimits. -/
instance preservesFiniteColimits [IsWeakSerreClass P] :
    PreservesFiniteColimits P.ι :=
  (isExact P).2

end Inclusion

end IsWeakSerreClass

end CategoryTheory.ObjectProperty
