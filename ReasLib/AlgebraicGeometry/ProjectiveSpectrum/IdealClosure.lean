module

public import ReasLib.Algebra.Module.Graded.Shift.NatInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import ReasLib.RingTheory.GradedAlgebra.Irrelevant
public import ReasLib.RingTheory.GradedAlgebra.PositiveGenerators
public import ReasLib.RingTheory.GradedAlgebra.Quotient
public import ReasLib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Ideal closure on projective spectra

This module constructs the homogeneous ideal recovered from the closed projective subscheme
defined by a homogeneous ideal.  The construction uses the quotient projective-spectrum map and
global sections of pullbacks of the ambient associated shifts in every degree. This all-degree
operation is distinct from period closure in a general weighted grading. The latter is constructed
separately by testing all multiples of an element against period-degree geometric sections.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry

section Closure

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The quotient homomorphism of a graded algebra by a homogeneous ideal. -/
noncomputable def projQuotientGradedHom (I : HomogeneousIdeal 𝒜) :
    𝒜 →+*ᵍ GradedAlgebra.Quotient.grading 𝒜 I.toIdeal where
  toRingHom := (Ideal.Quotient.mkₐ R I.toIdeal).toRingHom
  map_mem := fun ha ↦ GradedAlgebra.Quotient.mk_mem_grading 𝒜 I.toIdeal ha

/-- The morphism from the projective spectrum of a homogeneous quotient to the ambient
projective spectrum. -/
noncomputable def projQuotientMap (I : HomogeneousIdeal 𝒜) :
    -- Local instance justification (defeq pin): the result type must use the canonical
    -- homogeneous-quotient grading for definitional equality with the constructed Proj map.
    letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
    Proj (GradedAlgebra.Quotient.grading 𝒜 I.toIdeal) ⟶ Proj 𝒜 :=
  -- Local instance justification (defeq pin): the quotient grading has this canonical
  -- decomposition, and the resulting projective spectrum must use that exact structure.
  letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
  let ψ := projQuotientGradedHom 𝒜 I
  let hsurj : ∃ N : ℕ, ∀ d : ℕ, N ≤ d → Function.Surjective (ψ.gradedAddHom d) :=
    ⟨0, fun d _ ↦ GradedAlgebra.Quotient.componentMap_surjective 𝒜 I.toIdeal d⟩
  projMapOnTarget ψ (projMapMap ψ)
    (projMapDomain_eq_top_of_eventually_surjective hsurj)

/-- The projective-spectrum morphism induced by a homogeneous quotient is a closed immersion. -/
theorem projQuotientMap_isClosedImmersion (I : HomogeneousIdeal 𝒜) :
    -- Local instance justification (defeq pin): the theorem must use the same canonical
    -- homogeneous-quotient grading as `projQuotientMap` for definitional equality.
    letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
    IsClosedImmersion (projQuotientMap 𝒜 I) := sorry

/-- The degree-`n` global sections on `Proj(A/I)` of the pullback of the ambient associated
shift on `Proj(A)`. -/
abbrev projClosedSubschemeSections (I : HomogeneousIdeal 𝒜) (n : ℕ) : Type v :=
  -- Local instance justification (defeq pin): the quotient projective spectrum uses the
  -- canonical decomposition attached to the homogeneous quotient.
  letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
  let hself : SetLike.GradedSMul 𝒜 𝒜 :=
    @SetLike.GradedMul.toGradedSMul ℕ A _ _
      (Submodule R A) _ 𝒜 GradedRing.toGradedMonoid
  let hnat : SetLike.GradedSMul 𝒜
      (DirectSum.Decomposition.natToIntGrading 𝒜) :=
    @DirectSum.Decomposition.natToIntGrading_gradedSMul R _ A _ _
      A (Submodule R A) _ _ 𝒜 𝒜 hself
  let hshift : SetLike.GradedSMul 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ)) :=
    @GradedModule.instShiftGradingGradedSMul R A A _ _ _ _ _ _
      𝒜 (DirectSum.Decomposition.natToIntGrading 𝒜) hnat (n : ℤ)
  Γ((Scheme.Modules.pullback (projQuotientMap 𝒜 I)).obj
    (@Proj.AssociatedModule.sheaf R A A _ _ _ _ _ _
      (Submodule R A) _ _ 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ)) hshift _), ⊤)

/-- The canonical map from an ambient homogeneous component to the corresponding restricted
ambient-twist sections on the quotient projective spectrum. -/
noncomputable def projClosedSubschemeDegreeMap (I : HomogeneousIdeal 𝒜) (n : ℕ) :
    𝒜 n →+ projClosedSubschemeSections 𝒜 I n :=
  -- Local instance justification (defeq pin): the quotient projective spectrum uses the
  -- canonical decomposition attached to the homogeneous quotient.
  letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
  let hself : SetLike.GradedSMul 𝒜 𝒜 :=
    @SetLike.GradedMul.toGradedSMul ℕ A _ _
      (Submodule R A) _ 𝒜 GradedRing.toGradedMonoid
  let hnat : SetLike.GradedSMul 𝒜
      (DirectSum.Decomposition.natToIntGrading 𝒜) :=
    @DirectSum.Decomposition.natToIntGrading_gradedSMul R _ A _ _
      A (Submodule R A) _ _ 𝒜 𝒜 hself
  let hshift : SetLike.GradedSMul 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ)) :=
    @GradedModule.instShiftGradingGradedSMul R A A _ _ _ _ _ _
      𝒜 (DirectSum.Decomposition.natToIntGrading 𝒜) hnat (n : ℤ)
  let shiftEquiv : 𝒜 n ≃ₗ[R]
      GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ) 0 :=
    LinearEquiv.ofEq _ _ (by simp)
  let ambientShift :=
    @Proj.AssociatedModule.sheaf R A A _ _ _ _ _ _
      (Submodule R A) _ _ 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ)) hshift _
  let sectionMap :=
    @Proj.AssociatedModule.degreeZeroToGlobalSections R A A _ _ _ _ _ _
      (Submodule R A) _ _ 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) (n : ℤ)) hshift _
  (Scheme.Modules.globalSectionsPullback (projQuotientMap 𝒜 I) ambientShift).hom.comp <|
    sectionMap.toAddMonoidHom.comp shiftEquiv.toLinearMap.toAddMonoidHom

/-- The canonical additive map from a graded algebra to the direct sum of restricted
ambient-twist sections on the projective spectrum of a homogeneous quotient. -/
noncomputable def projClosedSubschemeSectionMap (I : HomogeneousIdeal 𝒜) :
    A →+ DirectSum ℕ (projClosedSubschemeSections 𝒜 I) :=
  (DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (projClosedSubschemeSections 𝒜 I) n).comp
      (projClosedSubschemeDegreeMap 𝒜 I n)).comp
        (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

/-- A homogeneous element is sent to the matching summand of the restricted-twist section
direct sum. -/
theorem projClosedSubschemeSectionMap_of (I : HomogeneousIdeal 𝒜) (n : ℕ) (a : 𝒜 n) :
    projClosedSubschemeSectionMap 𝒜 I (a : A) =
      DirectSum.of (projClosedSubschemeSections 𝒜 I) n
        (projClosedSubschemeDegreeMap 𝒜 I n a) := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 (a : A)) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

/-- The homogeneous ideal recovered from the kernel of the canonical restricted-twist section
map. -/
noncomputable def projClosedSubschemeIdeal (I : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  (Ideal.span ((projClosedSubschemeSectionMap 𝒜 I).ker : Set A)).homogeneousCore 𝒜

/-- Membership in the ideal recovered from a projective closed subscheme is vanishing under the
canonical restricted-twist section map. -/
theorem mem_projClosedSubschemeIdeal_iff (I : HomogeneousIdeal 𝒜) (x : A) :
    x ∈ projClosedSubschemeIdeal 𝒜 I ↔ projClosedSubschemeSectionMap 𝒜 I x = 0 := sorry

/-- Explicit name for the existing all-degree ambient pullback-twist recovery operation.
No meaning of the ambient shifts is changed by passing to this name. -/
abbrev projAllDegreeAmbientTwistIdeal (I : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  projClosedSubschemeIdeal 𝒜 I

/-- The geometric section map retaining just the degrees `n * d`. The product target records
these coordinates without changing any ambient twist. Its additive kernel alone need not be an
ideal of `A`; the ideal below therefore tests all multiples of an element. -/
noncomputable def projPeriodSectionMap (I : HomogeneousIdeal 𝒜) (d : ℕ) :
    A →+ ∀ n : ℕ, projClosedSubschemeSections 𝒜 I (n * d) where
  toFun a n := projClosedSubschemeDegreeMap 𝒜 I (n * d)
    (DirectSum.decompose 𝒜 a (n * d))
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp [DirectSum.decompose_add]

/-- Evaluation of the period section map is the canonical degree map on that component. -/
@[simp] theorem projPeriodSectionMap_apply (I : HomogeneousIdeal 𝒜) (d : ℕ) (a : A) (n : ℕ) :
    projPeriodSectionMap 𝒜 I d a n = projClosedSubschemeDegreeMap 𝒜 I (n * d)
      (DirectSum.decompose 𝒜 a (n * d)) := rfl

/-- The ideal of elements whose every multiple vanishes under the period-degree geometric
section map. This is constructed from sections, independently of any algebraic closure formula. -/
noncomputable def projPeriodVanishingIdeal (I : HomogeneousIdeal 𝒜) (d : ℕ) : Ideal A where
  carrier := {x | ∀ a : A, projPeriodSectionMap 𝒜 I d (a * x) = 0}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro x y hx hy a
    rw [mul_add, map_add, hx a, hy a, add_zero]
  smul_mem' := by
    intro r x hx a
    change projPeriodSectionMap 𝒜 I d (a * (r * x)) = 0
    rw [← mul_assoc, hx (a * r)]

/-- Membership in the period vanishing ideal tests the actual geometric section map on
all multiples, rather than membership in an algebraically prescribed closure. -/
theorem mem_projPeriodVanishingIdeal_iff (I : HomogeneousIdeal 𝒜) (d : ℕ) (x : A) :
    x ∈ projPeriodVanishingIdeal 𝒜 I d ↔
      ∀ a : A, projPeriodSectionMap 𝒜 I d (a * x) = 0 := Iff.rfl

/-- Period recovery of a homogeneous ideal: the homogeneous core of the ideal of principal
ideals invisible to period-degree geometric sections. Unlike all-degree ambient-twist recovery,
this may discard a nonzero section in a degree not divisible by `d`. -/
noncomputable def projPeriodClosedSubschemeIdeal (I : HomogeneousIdeal 𝒜) (d : ℕ) :
    HomogeneousIdeal 𝒜 :=
  (projPeriodVanishingIdeal 𝒜 I d).homogeneousCore 𝒜

/-- The saturation of a homogeneous ideal by powers of the irrelevant ideal. -/
noncomputable def projSaturation (I : HomogeneousIdeal 𝒜) : Ideal A :=
  ⨆ n : ℕ, I.toIdeal.colon
    (((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n : Ideal A) : Set A)

/-- An element belongs to the irrelevant-ideal saturation exactly when one power of the
irrelevant ideal sends it into the original ideal. -/
theorem mem_projSaturation_iff (I : HomogeneousIdeal 𝒜) (x : A) :
    x ∈ projSaturation 𝒜 I ↔
      ∃ n : ℕ, ∀ a ∈ ((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n : Ideal A),
        a * x ∈ I := by
  have hmono : Monotone (fun n : ℕ ↦ I.toIdeal.colon
      (((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n : Ideal A) : Set A)) := by
    intro n m hnm
    apply Submodule.colon_mono le_rfl
    exact Ideal.pow_le_pow_right hnm
  rw [projSaturation, Submodule.mem_iSup_of_directed _ hmono.directed_le]
  simp only [Submodule.mem_colon, smul_eq_mul, mul_comm]
  rfl

/-- The degree-component saturation set `{x | 𝒜 n * x ⊆ I for some n}`. -/
def projDegreeOneSaturationSet (I : Ideal A) : Set A :=
  {x | ∃ n : ℕ, ∀ a : A, a ∈ 𝒜 n → a * x ∈ I}

/-- The degree-multiple closure, tested on each homogeneous component of an element.
For the degree-`i` component `xᵢ`, every product `b * xᵢ` of degree `n * d` must lie in
`I` for all sufficiently large `n`. On a homogeneous element this is the source condition
`(A * x)_(n*d) ⊆ I`; applying it componentwise also includes nonhomogeneous elements in
the graded closure. -/
def projDegreeMultipleClosureSet (I : Ideal A) (d : ℕ) : Set A :=
  {x | ∀ i : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ j : ℕ, j + i = n * d →
    ∀ b : A, b ∈ 𝒜 j → b * GradedRing.proj 𝒜 i x ∈ I}

/-- On a homogeneous element, degree-multiple closure is exactly eventual containment of
the degree-`n * d` part of its principal ideal. -/
theorem mem_projDegreeMultipleClosureSet_iff_of_mem (I : Ideal A) (d i : ℕ)
    {x : A} (hx : x ∈ 𝒜 i) :
    x ∈ projDegreeMultipleClosureSet 𝒜 I d ↔
      ∀ᶠ n : ℕ in Filter.atTop, ∀ a : A,
        a ∈ 𝒜 (n * d) → a ∈ Ideal.span ({x} : Set A) → a ∈ I := by
  classical
  have hproj : GradedRing.proj 𝒜 i x = x :=
    DirectSum.decompose_of_mem_same 𝒜 hx
  constructor
  · intro h
    filter_upwards [h i] with n hn
    intro a ha hax
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hax
    have he := DirectSum.decompose_of_mem_same 𝒜 ha
    by_cases hi : i ≤ n * d
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hx hi] at he
      rw [← he]
      rw [hproj] at hn
      exact hn (n * d - i) (Nat.sub_add_cancel hi) _ (SetLike.coe_mem _)
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hx hi] at he
      rw [← he]
      exact I.zero_mem
  · intro h k
    by_cases hk : k = i
    · subst k
      filter_upwards [h] with n hn
      intro j hj b hb
      rw [hproj]
      apply hn (b * x)
      · simpa [hj] using SetLike.GradedMul.mul_mem hb hx
      · exact Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩
    · apply Filter.Eventually.of_forall
      intro n j hj b hb
      have hz : GradedRing.proj 𝒜 k x = 0 :=
        DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm hk)
      rw [hz, mul_zero]
      exact I.zero_mem

/-- In a degree-one-generated algebra, the `n`th irrelevant-ideal power is generated by
the degree-`n` component. No finiteness hypothesis is needed. -/
theorem projIrrelevant_pow_eq_span_of_generatedBy_one
    (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1) (n : ℕ) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n = Ideal.span (𝒜 n : Set A) := by
  classical
  let J := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hspan : Ideal.span (𝒜 1 : Set A) = J :=
    (HomogeneousIdeal.adjoin_eq_top_iff_span_eq_irrelevant
      (fun {_} hx ↦ ⟨1, Nat.zero_lt_one, hx⟩)).mp hgenerated
  have hcomponent : ∀ k : ℕ, ∀ a : A, a ∈ 𝒜 k → a ∈ J ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a ha
      have haJ : a ∈ Ideal.span (𝒜 1 : Set A) := by
        rw [hspan]
        exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Nat.succ_pos k) ha
      have hproj : ∀ y ∈ Ideal.span (𝒜 1 : Set A), ∀ b : A,
          (DirectSum.decompose 𝒜 (b * y) (k + 1) : A) ∈ J ^ (k + 1) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          intro b
          rw [DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hy (by omega)]
          rw [pow_succ]
          exact Ideal.mul_mem_mul (ih _ (SetLike.coe_mem _))
            (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one hy)
        | zero =>
          intro b
          simpa using (J ^ (k + 1)).zero_mem
        | add y z hy hz iy iz =>
          intro b
          simpa only [mul_add, DirectSum.decompose_add, DirectSum.add_apply,
            AddMemClass.coe_add] using (J ^ (k + 1)).add_mem (iy b) (iz b)
        | smul c y hy iy =>
          intro b
          simpa only [smul_eq_mul, mul_assoc] using iy (b * c)
      simpa only [one_mul, DirectSum.decompose_of_mem_same 𝒜 ha] using hproj a haJ 1
  have hle : ∀ k : ℕ, J ^ k ≤ Ideal.span (𝒜 k : Set A) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (SetLike.one_mem_graded 𝒜)
    | succ k ih =>
      rw [pow_succ]
      calc
        J ^ k * J ≤ Ideal.span (𝒜 k : Set A) * Ideal.span (𝒜 1 : Set A) :=
          mul_le_mul' ih (le_of_eq hspan.symm)
        _ ≤ Ideal.span (𝒜 (k + 1) : Set A) := by
          rw [Ideal.span_mul_span']
          apply Ideal.span_le.mpr
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact Ideal.subset_span (SetLike.GradedMul.mul_mem ha hb)
  exact le_antisymm (hle n) (Ideal.span_le.mpr (hcomponent n))

/-- For an algebra generated in degree one, irrelevant-ideal saturation is the same as
degree-component saturation. -/
theorem projSaturation_eq_degreeOneSaturationSet [IsNoetherianRing A]
    (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1) (I : HomogeneousIdeal 𝒜) :
    (projSaturation 𝒜 I : Set A) = projDegreeOneSaturationSet 𝒜 I.toIdeal := by
  ext x
  change x ∈ projSaturation 𝒜 I ↔ x ∈ projDegreeOneSaturationSet 𝒜 I.toIdeal
  rw [mem_projSaturation_iff]
  change (∃ n : ℕ, ∀ a ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n,
      a * x ∈ I) ↔ ∃ n : ℕ, ∀ a : A, a ∈ 𝒜 n → a * x ∈ I
  simp_rw [projIrrelevant_pow_eq_span_of_generatedBy_one 𝒜 hgenerated]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun a ha ↦ hn a (Ideal.subset_span ha)⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, fun a ha ↦ ?_⟩
    induction ha using Submodule.span_induction with
    | mem a ha => exact hn a ha
    | zero => simpa using I.toIdeal.zero_mem
    | add a b ha hb ia ib => simpa [add_mul] using I.toIdeal.add_mem ia ib
    | smul c a ha ia => simpa [smul_eq_mul, mul_assoc] using I.toIdeal.mul_mem_left c ia

/-- For a Noetherian algebra generated in degree one, the ideal recovered from the associated
projective closed subscheme is its degree-component saturation. -/
theorem projClosedSubschemeIdeal_eq_degreeOneSaturation [IsNoetherianRing A]
    (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1) (I : HomogeneousIdeal 𝒜) :
    (projClosedSubschemeIdeal 𝒜 I : Set A) =
      projDegreeOneSaturationSet 𝒜 I.toIdeal := sorry

/-- In a Noetherian algebra generated in degree one, the ideals fixed by projective closure are
exactly the ideals equal to their irrelevant-ideal saturation. -/
theorem projClosedSubschemeIdeal_eq_self_iff_saturated [IsNoetherianRing A]
    (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1) (I : HomogeneousIdeal 𝒜) :
    projClosedSubschemeIdeal 𝒜 I = I ↔ I.toIdeal = projSaturation 𝒜 I := by
  have h : (projClosedSubschemeIdeal 𝒜 I : Set A) = (projSaturation 𝒜 I : Set A) :=
    (projClosedSubschemeIdeal_eq_degreeOneSaturation 𝒜 hgenerated I).trans
      (projSaturation_eq_degreeOneSaturationSet 𝒜 hgenerated I).symm
  constructor
  · intro heq
    apply SetLike.coe_injective
    exact (congrArg (fun J : HomogeneousIdeal 𝒜 ↦ (J : Set A)) heq).symm.trans h
  · intro heq
    apply SetLike.coe_injective
    exact h.trans (congrArg (fun J : Ideal A ↦ (J : Set A)) heq).symm

end Closure

section IntegerGrading

variable {A : Type v} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

/-- For a Noetherian graded ring, period recovery from geometric sections is detected by
componentwise eventual containment in degrees divisible by the generator period. This is the
period/Veronese reading of the last formula in Stacks 0BXK; it is not a formula for the
all-degree ambient pullback-twist operation `projClosedSubschemeIdeal`. -/
theorem projPeriodClosedSubschemeIdeal_eq_degreeMultipleClosure [IsNoetherianRing A]
    (G : GradedAlgebra.PositiveGenerators 𝒜) (I : HomogeneousIdeal 𝒜) :
    (projPeriodClosedSubschemeIdeal 𝒜 I G.period : Set A) =
      projDegreeMultipleClosureSet 𝒜 I.toIdeal G.period := sorry

end IntegerGrading

end AlgebraicGeometry
