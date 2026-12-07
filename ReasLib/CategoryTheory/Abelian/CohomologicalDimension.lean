module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# Cohomological-Dimension Functions

This file packages the categorical input used by dimension-lowering resolutions in an abelian
category.  The numerical function is kept separate from complex-level convergence conditions:
its zero locus supplies monomorphic replacements, while biproducts and short exact sequences
carry the two dimension estimates.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory.CohomologicalDimension

open ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The object property consisting of the objects on which `d` vanishes. -/
@[stacks 07K6]
def zeroLocus (d : A → WithTop ℕ) : ObjectProperty A :=
  fun X ↦ d X = 0

namespace ZeroLocus

/-- Membership in the zero locus is the numerical condition `d X = 0`. -/
@[simp]
theorem mem_iff (d : A → WithTop ℕ) (X : A) :
    zeroLocus d X ↔ d X = 0 := Iff.rfl

end ZeroLocus

/-- 07K6 (Lemma 13.32.1): the categorical axioms on a cohomological-dimension function.

Every object embeds into the zero locus, binary biproducts satisfy the maximum estimate, and the
right term of a short exact sequence has dimension at most the maximum of the middle dimension
and the predecessor of the left dimension. -/
@[stacks 07K6]
class IsFunction (d : A → WithTop ℕ) : Prop where
  /-- Every object embeds monomorphically into an object of dimension zero. -/
  hasMonoEmbedding : HasMonoEmbedding (zeroLocus d)
  /-- The dimension of a binary biproduct is bounded by the maximum of the two dimensions. -/
  biprod_le_max (X Y : A) : d (X ⊞ Y) ≤ max (d X) (d Y)
  /-- The right-term estimate associated to a short exact sequence. -/
  shortExact_right_le_max {S : ShortComplex A} (hS : S.ShortExact) :
    d S.X₃ ≤ max (d S.X₁ - 1) (d S.X₂)

attribute [instance] IsFunction.hasMonoEmbedding

namespace IsFunction

/-- 07K6 (Lemma 13.32.1): the three source conditions, exposed together as the semantic
specification of a cohomological-dimension function. -/
@[stacks 07K6]
theorem axioms_iff (d : A → WithTop ℕ) :
    IsFunction d ↔
      (∀ X : A, ∃ Y : A, d Y = 0 ∧ ∃ f : X ⟶ Y, Mono f) ∧
        (∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y)) ∧
          (∀ {S : ShortComplex A}, S.ShortExact →
            d S.X₃ ≤ max (d S.X₁ - 1) (d S.X₂)) := by
  constructor
  · intro h
    exact ⟨fun X => h.hasMonoEmbedding.exists_mono X, h.biprod_le_max,
      fun hS => h.shortExact_right_le_max hS⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁⟩, h₂, h₃⟩

/-- The constant-zero function is a cohomological-dimension function. -/
instance instZero : IsFunction (fun _ : A ↦ (0 : WithTop ℕ)) where
  hasMonoEmbedding := ⟨fun X => ⟨X, rfl, 𝟙 X, inferInstance⟩⟩
  biprod_le_max _ _ := by simp
  shortExact_right_le_max _ := by simp

variable {d : A → WithTop ℕ} [h_d : IsFunction d]

include h_d

/-- A zero object has dimension zero. -/
@[stacks 07K6]
theorem zero_eq : d (0 : A) = 0 := by
  obtain ⟨M, hM, f, hf⟩ := HasMonoEmbedding.exists_mono (P := zeroLocus d) (0 : A)
  let S : ShortComplex A := ShortComplex.mk (𝟙 M) (0 : M ⟶ 0) (by simp)
  have hS : S.ShortExact := { exact := (S.exact_iff_epi rfl).2 inferInstance }
  apply le_antisymm _ zero_le
  simpa [S, show d M = 0 from hM] using shortExact_right_le_max (d := d) hS

/-- A cohomological-dimension function takes equal values on isomorphic objects. -/
theorem eq_of_iso {X Y : A} (e : X ≅ Y) : d X = d Y := by
  have hle {U V : A} (i : U ≅ V) : d V ≤ d U := by
    let S : ShortComplex A := ShortComplex.mk (0 : 0 ⟶ U) i.hom (by simp)
    have hS : S.ShortExact := { exact := (S.exact_iff_mono rfl).2 inferInstance }
    simpa [S, zero_eq (d := d)] using shortExact_right_le_max (d := d) hS
  exact le_antisymm (hle e.symm) (hle e)

end IsFunction

namespace ZeroLocus

/-- The zero locus contains a zero object. -/
instance containsZero {d : A → WithTop ℕ} [IsFunction d] :
    (zeroLocus d).ContainsZero :=
  ⟨0, isZero_zero A, IsFunction.zero_eq⟩

/-- The zero locus is closed under isomorphisms. -/
instance closedUnderIso {d : A → WithTop ℕ} [IsFunction d] :
    (zeroLocus d).IsClosedUnderIsomorphisms where
  of_iso e hX := (IsFunction.eq_of_iso (d := d) e).symm.trans hX

/-- The zero locus is closed under binary biproducts. -/
theorem biprod_eq_zero {d : A → WithTop ℕ} [IsFunction d]
    {X Y : A} (hX : d X = 0) (hY : d Y = 0) :
    d (X ⊞ Y) = 0 := by
  apply le_antisymm _ zero_le
  simpa [hX, hY] using IsFunction.biprod_le_max (d := d) X Y

/-- The zero locus is closed under binary products. -/
instance closedUnderProducts {d : A → WithTop ℕ} [IsFunction d] :
    (zeroLocus d).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let q := p.toLimitPresentation.changeDiag (diagramIsoPair p.diag).symm
    exact (IsFunction.eq_of_iso (d := d)
      (q.isLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _))).trans
        (biprod_eq_zero (p.prop_diag_obj ⟨WalkingPair.left⟩)
          (p.prop_diag_obj ⟨WalkingPair.right⟩))

/-- The zero locus is closed under binary coproducts. -/
instance closedUnderCoproducts {d : A → WithTop ℕ} [IsFunction d] :
    (zeroLocus d).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let q := p.toColimitPresentation.changeDiag (diagramIsoPair p.diag).symm
    exact (IsFunction.eq_of_iso (d := d)
      (q.isColimit.coconePointUniqueUpToIso (BinaryBiproduct.isColimit _ _))).trans
        (biprod_eq_zero (p.prop_diag_obj ⟨WalkingPair.left⟩)
          (p.prop_diag_obj ⟨WalkingPair.right⟩))

/-- In a short exact sequence, zero dimension of the left and middle terms implies zero
dimension of the right term. -/
theorem right_eq_zero_of_shortExact {d : A → WithTop ℕ} [IsFunction d]
    {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : d S.X₁ = 0) (h₂ : d S.X₂ = 0) : d S.X₃ = 0 := by
  apply le_antisymm _ zero_le
  simpa [h₁, h₂] using IsFunction.shortExact_right_le_max (d := d) hS

end ZeroLocus

namespace IsFunction

variable {d : A → WithTop ℕ} [h_d : IsFunction d]

include h_d

/-- The general one-step dimension estimate for the cokernel of a biproduct lift. -/
@[stacks 07K6]
theorem cokernelBiprodLift_le {X Y M : A} (ι : X ⟶ M) [Mono ι] (f : X ⟶ Y) :
    d (cokernel (biprod.lift ι f)) ≤ max (d X - 1) (max (d M) (d Y)) := by
  let S := ShortComplex.mk (biprod.lift ι f) (cokernel.π (biprod.lift ι f))
    (cokernel.condition _)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _) }
  exact (shortExact_right_le_max (d := d) hS).trans
    (max_le_max le_rfl (biprod_le_max (d := d) M Y))

/-- If the first biproduct summand has dimension zero, the one-step cokernel estimate depends
only on the dimensions of the source and the other summand. -/
theorem cokernelBiprodLift_le_max {X Y M : A} (ι : X ⟶ M) [Mono ι]
    (f : X ⟶ Y) (hM : d M = 0) :
    d (cokernel (biprod.lift ι f)) ≤ max (d X - 1) (d Y) := by
  simpa [hM] using cokernelBiprodLift_le (d := d) ι f

/-- If all three objects in an elementary replacement step have dimension zero, then its new
cokernel term also has dimension zero. -/
@[stacks 07K6]
theorem cokernelBiprodLift_eq_zero {X Y M : A} (ι : X ⟶ M) [Mono ι]
    (f : X ⟶ Y) (hX : d X = 0) (hY : d Y = 0) (hM : d M = 0) :
    d (cokernel (biprod.lift ι f)) = 0 := by
  apply le_antisymm _ zero_le
  simpa [hX, hY] using cokernelBiprodLift_le_max (d := d) ι f hM

end IsFunction

/-- The epi/kernel dual of `IsFunction`, used for left-derived dimension lowering.
The mono/cokernel interface remains unchanged. -/
class IsHomologicalFunction (d : A → WithTop ℕ) : Prop where
  /-- Every object is a quotient of an object of dimension zero. -/
  hasEpiCover : HasEpiCover (zeroLocus d)
  /-- Binary biproducts satisfy the maximum estimate. -/
  biprod_le_max (X Y : A) : d (X ⊞ Y) ≤ max (d X) (d Y)
  /-- The kernel-term estimate in a short exact sequence. -/
  shortExact_left_le_max {S : ShortComplex A} (hS : S.ShortExact) :
    d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂)

attribute [instance] IsHomologicalFunction.hasEpiCover

namespace IsHomologicalFunction

/-- The unbundled epi/kernel criterion, with no chosen covers. -/
theorem axioms_iff (d : A → WithTop ℕ) :
    IsHomologicalFunction d ↔
      (∀ X : A, ∃ Y : A, d Y = 0 ∧ ∃ f : Y ⟶ X, Epi f) ∧
        (∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y)) ∧
          (∀ {S : ShortComplex A}, S.ShortExact →
            d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂)) := by
  constructor
  · intro h
    exact ⟨fun X => h.hasEpiCover.exists_epi X, h.biprod_le_max,
      fun hS => h.shortExact_left_le_max hS⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁⟩, h₂, h₃⟩

instance instZero : IsHomologicalFunction (fun _ : A ↦ (0 : WithTop ℕ)) where
  hasEpiCover := ⟨fun X => ⟨X, rfl, 𝟙 X, inferInstance⟩⟩
  biprod_le_max _ _ := by simp
  shortExact_left_le_max _ := by simp

variable {d : A → WithTop ℕ} [IsHomologicalFunction d]

/-- The general one-step estimate for the kernel of a biproduct descent. -/
theorem kernelBiprodDesc_le {X Y P : A} (π : P ⟶ X) [Epi π] (f : Y ⟶ X) :
    d (kernel (biprod.desc π f)) ≤ max (d X - 1) (max (d P) (d Y)) := by
  let S := ShortComplex.mk (kernel.ι (biprod.desc π f)) (biprod.desc π f)
    (kernel.condition _)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel _) }
  exact (shortExact_left_le_max (d := d) hS).trans
    (max_le_max le_rfl (biprod_le_max (d := d) P Y))

/-- A dimension-zero cover lowers the dimension of the adjacent kernel term. -/
theorem kernelBiprodDesc_le_max {X Y P : A} (π : P ⟶ X) [Epi π]
    (f : Y ⟶ X) (hP : d P = 0) :
    d (kernel (biprod.desc π f)) ≤ max (d X - 1) (d Y) := by
  simpa [hP] using kernelBiprodDesc_le (d := d) π f

/-- A replacement step preserves zero dimension when all input terms have zero dimension. -/
theorem kernelBiprodDesc_eq_zero {X Y P : A} (π : P ⟶ X) [Epi π]
    (f : Y ⟶ X) (hX : d X = 0) (hY : d Y = 0) (hP : d P = 0) :
    d (kernel (biprod.desc π f)) = 0 := by
  apply le_antisymm _ zero_le
  simpa [hX, hY] using kernelBiprodDesc_le_max (d := d) π f hP

end IsHomologicalFunction

end CategoryTheory.CohomologicalDimension
