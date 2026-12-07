module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen.Power
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module

/-!
# Localized twisted graded sections

This file constructs the degree-zero homogeneous localization of twisted global sections away
from an invertible-module section and its canonical linear comparison with sections on the
section's nonvanishing open.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace GradedSections

/-- The degree-`n` homogeneous submodule of the integer-graded twisted section module, restricted
to nonnegative degrees. -/
abbrev twistedGrading
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℕ) :
    Submodule (RingedSpace.globalSectionsRing X.toRingedSpace)
      (RingedSpace.GradedSections.twisted L F) :=
  LinearMap.range <|
    DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
      (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ)

/-- Reading the specified component recovers a homogeneous numerator exactly. -/
theorem twistedGrading_lof_component
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℕ)
    (m : twistedGrading L F n) :
    DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
        (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ)
        ((m : RingedSpace.GradedSections.twisted L F) (n : ℤ)) =
      (m : RingedSpace.GradedSections.twisted L F) := by
  obtain ⟨a, ha⟩ := m.2
  rw [← ha, DirectSum.lof_apply]

/-- Multiplication by a homogeneous section of degree `i` sends a twisted homogeneous section of
degree `j` to degree `i + j`. -/
theorem smul_mem_twistedGrading
    (L : X.Modules) [Invertible L] (F : X.Modules)
    {i j : ℕ} {r : RingedSpace.GradedSections.ring L}
    {m : RingedSpace.GradedSections.twisted L F}
    (hr : r ∈ RingedSpace.GradedSections.grading L i)
    (hm : m ∈ twistedGrading L F j) :
    r • m ∈ twistedGrading L F (i + j) := by
  let a := (DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) i).symm ⟨r, hr⟩
  have ha : DirectSum.of (RingedSpace.GradedSections.degree L) i a = r :=
    congrArg Subtype.val ((DirectSum.InternalGrading.summandEquiv
      (RingedSpace.GradedSections.degree L) i).apply_symm_apply ⟨r, hr⟩)
  obtain ⟨b, hb⟩ := hm
  change ∃ c, DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
    (fun k ↦ RingedSpace.GradedSections.twistedDegree L F k) ((i + j : ℕ) : ℤ) c = r • m
  rw [Nat.cast_add, ← ha, ← hb]
  refine ⟨RingedSpace.GradedSections.smul L F a b, ?_⟩
  exact (RingedSpace.GradedSections.of_smul_of (X := X.toRingedSpace) L F a b).symm

/-- The internal grading of the section ring acts compatibly on the nonnegative twisted
homogeneous submodules. -/
noncomputable instance instGradedSMulTwistedGrading
    (L : X.Modules) [Invertible L] (F : X.Modules) :
    SetLike.GradedSMul
      (RingedSpace.GradedSections.grading L)
      (twistedGrading L F) where
  smul_mem := fun i j r m hr hm ↦
    by
      simpa only [vadd_eq_add] using
        smul_mem_twistedGrading L F (i := i) (j := j) (r := r) (m := m) hr hm

/-- A global section of `L`, regarded as a degree-one homogeneous element of its graded section
ring. -/
noncomputable def degreeOne
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    RingedSpace.GradedSections.grading L 1 :=
  DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) 1
    ((RingedSpace.TensorPower.oneIso L).inv.val.app (op ⊤) s)

end GradedSections

/-- The degree-zero homogeneous localization of the twisted graded section module away from a
degree-one section. -/
abbrev localizedTwistedGlobalSections
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :=
  HomogeneousLocalization.Away.Module.degreeZeroPart
    (RingedSpace.GradedSections.grading L)
    (GradedSections.twistedGrading L F)
    (GradedSections.degreeOne L s)

namespace GradedSections

/-- The standard degree-zero localized fraction `m / s^n`. -/
noncomputable def localizedTwistedMk
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    localizedTwistedGlobalSections L F s :=
  let numerator : twistedGrading L F n :=
    ⟨DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
        (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ) m,
      ⟨m, rfl⟩⟩
  let denominatorDegreeNumerator : twistedGrading L F (n • (1 : ℕ)) :=
    ⟨numerator.1, by simpa using numerator.2⟩
  ⟨HomogeneousLocalization.Away.Module.powMkHomogeneous
      (RingedSpace.GradedSections.grading L) (twistedGrading L F)
      (degreeOne L s) n denominatorDegreeNumerator,
    HomogeneousLocalization.Away.Module.powMkHomogeneous_mem_degreeZeroPart
      (RingedSpace.GradedSections.grading L) (twistedGrading L F)
      (degreeOne L s) denominatorDegreeNumerator⟩

/-- Every localized twisted section admits a standard homogeneous fraction representative. -/
theorem exists_localizedTwistedMk_eq
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (z : localizedTwistedGlobalSections L F s) :
    ∃ n : ℕ, ∃ m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ),
      z = localizedTwistedMk L F s n m := by
  obtain ⟨n, m, hm⟩ := (HomogeneousLocalization.Away.Module.mem_degreeZeroPart_iff
    (RingedSpace.GradedSections.grading L) (twistedGrading L F)
    (degreeOne L s)).mp z.2
  have hmem : (m : RingedSpace.GradedSections.twisted L F) ∈ twistedGrading L F n := by
    simpa using m.2
  obtain ⟨a, ha⟩ := hmem
  refine ⟨n, a, Subtype.ext ?_⟩
  simpa only [localizedTwistedMk, HomogeneousLocalization.Away.Module.powMkHomogeneous,
    ha] using hm

/-- Additive maps out of the localized twisted section module agree when they agree on every
standard homogeneous fraction. -/
theorem localizedTwisted_hom_ext
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    {A : Type v} [AddCommMonoid A]
    {f g : localizedTwistedGlobalSections L F s →+ A}
    (h : ∀ n : ℕ, ∀ m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ),
      f (localizedTwistedMk L F s n m) = g (localizedTwistedMk L F s n m)) :
    f = g := by
  ext z
  obtain ⟨n, m, rfl⟩ := exists_localizedTwistedMk_eq L F s z
  exact h n m

end GradedSections

/-- Sections of `F` on the nonvanishing open of a global section of an invertible module. -/
abbrev nonvanishingOpenSections
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :=
  Γ(F, RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s))

namespace GradedSections

/-- The section on the nonvanishing open represented by the homogeneous fraction `m / s^n`:
restrict `m` and contract its tensor-power factor through the canonical trivialization of `L`. -/
noncomputable def localizedTwistedFractionValue
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    nonvanishingOpenSections L F s :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  SheafOfModules.sectionsOverEquiv F U <|
    SheafOfModules.sectionsMap
      (Invertible.nonvanishingTwistContraction L F s n) <|
      (SheafOfModules.sectionsOverEquiv (F ⊗ (L ^⊗ (n : ℤ))) U).symm
        (((F ⊗ (L ^⊗ (n : ℤ))).val.map
          (homOfLE le_top).op).hom m)

/-- Reinsert the specified denominator after evaluating a fraction. This recovers the
actual restricted numerator, so the normalization is anchored to the original section. -/
theorem localizedTwistedFractionValue_reconstruct
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    (Invertible.nonvanishingTwistInsertion L F s n).val.app
        (op (Over.mk (𝟙 (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)))))
        (localizedTwistedFractionValue L F s n m) =
      ((F ⊗ (L ^⊗ (n : ℤ))).val.map
        (homOfLE (show RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s) ≤ ⊤ from le_top)).op) m := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let H := F ⊗ (L ^⊗ (n : ℤ))
  let C := Invertible.nonvanishingTwistContraction L F s n
  let I := Invertible.nonvanishingTwistInsertion L F s n
  let z := H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op m
  change I.val.app (op (Over.mk (𝟙 U)))
    (C.val.app (op (Over.mk (𝟙 U))) (H.val.map (𝟙 (op U)) z)) = z
  have hid : H.val.map (𝟙 (op U)) z = z :=
    ConcreteCategory.congr_hom (H.val.presheaf.map_id (op U)) z
  rw [hid]
  exact congrArg (fun f ↦ f.val.app (op (Over.mk (𝟙 U))) z)
    (Invertible.nonvanishingTwistContraction_comp_insertion L F s n)

/-- Restriction and contraction are additive in the specified homogeneous numerator. -/
theorem localizedTwistedFractionValue_add
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ)
    (m m' : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    localizedTwistedFractionValue L F s n (m + m') =
      localizedTwistedFractionValue L F s n m + localizedTwistedFractionValue L F s n m' := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let H := F ⊗ (L ^⊗ (n : ℤ))
  let C := Invertible.nonvanishingTwistContraction L F s n
  let a := (C.val.app (op (Over.mk (𝟙 U)))).hom.toAddMonoidHom
  let b := (H.val.map (𝟙 (op U))).hom.toAddMonoidHom
  let c := (H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.toAddMonoidHom
  exact (a.comp (b.comp c)).map_add m m'

/-- A zero numerator contracts to the zero section in every denominator degree. -/
theorem localizedTwistedFractionValue_zero
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    localizedTwistedFractionValue L F s n 0 = 0 := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let H := F ⊗ (L ^⊗ (n : ℤ))
  let C := Invertible.nonvanishingTwistContraction L F s n
  change ((C.val.app (op (Over.mk (𝟙 U)))).hom)
    (((H.val.map (𝟙 (op U))).hom)
      (((H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom) 0)) = 0
  let a := (C.val.app (op (Over.mk (𝟙 U)))).hom.toAddMonoidHom
  let b := (H.val.map (𝟙 (op U))).hom.toAddMonoidHom
  let c := (H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.toAddMonoidHom
  exact (a.comp (b.comp c)).map_zero

open scoped Classical in
/-- A nonzero homogeneous power of a degree-one element has a unique degree, even
when the section ring has zero divisors. -/
theorem degreeOne_pow_log
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (n : ℕ)
    (hn : (degreeOne L s : RingedSpace.GradedSections.ring L) ^ n ≠ 0) :
    Submonoid.log (Submonoid.pow
      (degreeOne L s : RingedSpace.GradedSections.ring L) n) = n := by
  classical
  let f := degreeOne L s
  let t := Submonoid.pow (f : RingedSpace.GradedSections.ring L) n
  have heq : (f : RingedSpace.GradedSections.ring L) ^ Submonoid.log t = f ^ n :=
    congrArg Subtype.val (Submonoid.pow_log_eq_self t)
  have hdeg := DirectSum.degree_eq_of_mem_mem
    (RingedSpace.GradedSections.grading L)
    (SetLike.pow_mem_graded (Submonoid.log t) f.2)
    (heq.symm ▸ SetLike.pow_mem_graded n f.2)
    (show (f : RingedSpace.GradedSections.ring L) ^ Submonoid.log t ≠ 0 by
      rw [heq]; exact hn)
  simpa using hdeg

/-- A nilpotent denominator has empty nonvanishing open; every contracted fraction
therefore vanishes, in every numerator degree and for an arbitrary coefficient module. -/
theorem localizedTwistedFractionValue_eq_zero_of_pow_eq_zero
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (k n : ℕ) (hk : (degreeOne L s : RingedSpace.GradedSections.ring L) ^ k = 0)
    (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    localizedTwistedFractionValue L F s n m = 0 := sorry

/-- Evaluate an ordinary localization representative by its denominator's least power
exponent and the corresponding homogeneous numerator component. -/
noncomputable def twistedRepresentativeValue
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (p : RingedSpace.GradedSections.twisted L F ×
      Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L)) :
    nonvanishingOpenSections L F s := by
  classical
  let n := Submonoid.log p.2
  exact localizedTwistedFractionValue L F s n (p.1 (n : ℤ))

/-- At a fixed ordinary denominator, the component-and-contraction formula is additive. -/
theorem twistedRepresentativeValue_add_same_den
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (m m' : RingedSpace.GradedSections.twisted L F)
    (t : Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L)) :
    twistedRepresentativeValue L F s (m + m', t) =
      twistedRepresentativeValue L F s (m, t) + twistedRepresentativeValue L F s (m', t) := by
  classical
  dsimp only [twistedRepresentativeValue]
  change localizedTwistedFractionValue L F s (Submonoid.log t)
      (m (Submonoid.log t : ℤ) + m' (Submonoid.log t : ℤ)) = _
  exact localizedTwistedFractionValue_add L F s _ _ _

/-- The displayed numerator/denominator formula respects the ordinary localization relation. -/
theorem twistedRepresentativeValue_sound
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (p q : RingedSpace.GradedSections.twisted L F ×
      Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))
    (h : p ≈ q) :
    twistedRepresentativeValue L F s p = twistedRepresentativeValue L F s q := sorry

/-- The raw formula on every homogeneous power representative, including repeated powers. -/
theorem twistedRepresentativeValue_pow
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    twistedRepresentativeValue L F s
      (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
        (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ) m,
        Submonoid.pow (degreeOne L s : RingedSpace.GradedSections.ring L) n) =
      localizedTwistedFractionValue L F s n m := by
  classical
  by_cases hz : (degreeOne L s : RingedSpace.GradedSections.ring L) ^ n = 0
  · unfold twistedRepresentativeValue
    exact (localizedTwistedFractionValue_eq_zero_of_pow_eq_zero L F s n _ hz _).trans
      (localizedTwistedFractionValue_eq_zero_of_pow_eq_zero L F s n n hz m).symm
  · unfold twistedRepresentativeValue
    rw [degreeOne_pow_log L s n hz]
    simp only [DirectSum.lof_apply]

/-- Quotient descent of the explicit component-and-denominator formula. -/
noncomputable def twistedQuotientValue
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (z : LocalizedModule
      (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))
      (RingedSpace.GradedSections.twisted L F)) : nonvanishingOpenSections L F s :=
  LocalizedModule.liftOn z (twistedRepresentativeValue L F s)
    (twistedRepresentativeValue_sound L F s)

/-- Additivity of the explicit quotient map, proved using a common ordinary denominator. -/
theorem twistedQuotientValue_add
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (x y : LocalizedModule
      (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))
      (RingedSpace.GradedSections.twisted L F)) :
    twistedQuotientValue L F s (x + y) = twistedQuotientValue L F s x + twistedQuotientValue L F s y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h m m' t u =>
      have hm : LocalizedModule.mk m t = LocalizedModule.mk (u • m) (t * u) :=
        (LocalizedModule.mk_cancel_common_right t u m).symm
      have hm' : LocalizedModule.mk m' u = LocalizedModule.mk (t • m') (t * u) :=
        (LocalizedModule.mk_cancel_common_left t u m').symm
      have hsum : LocalizedModule.mk (u • m) (t * u) + LocalizedModule.mk (t • m') (t * u) =
          LocalizedModule.mk (u • m + t • m') (t * u) := by
        rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_right]
      rw [hm, hm', hsum]
      simp only [twistedQuotientValue, LocalizedModule.liftOn_mk]
      exact twistedRepresentativeValue_add_same_den L F s _ _ _

/-- Descent retains the specified value on a homogeneous numerator and a power denominator. -/
theorem twistedQuotientValue_pow
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    twistedQuotientValue L F s
      (LocalizedModule.mk
        (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
          (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ) m)
        (Submonoid.pow (degreeOne L s : RingedSpace.GradedSections.ring L) n)) =
      localizedTwistedFractionValue L F s n m := by
  rw [twistedQuotientValue, LocalizedModule.liftOn_mk]
  exact twistedRepresentativeValue_pow L F s n m

/-- Equal standard localized fractions have equal values after restriction and contraction on the
nonvanishing open. -/
theorem localizedTwistedFractionValue_eq_of_mk_eq
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    {n n' : ℕ}
    {m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)}
    {m' : RingedSpace.GradedSections.twistedDegree L F (n' : ℤ)}
    (h : localizedTwistedMk L F s n m = localizedTwistedMk L F s n' m') :
    localizedTwistedFractionValue L F s n m =
      localizedTwistedFractionValue L F s n' m' := by
  have h' := congrArg (fun z : localizedTwistedGlobalSections L F s ↦
    twistedQuotientValue L F s z.1) h
  exact (twistedQuotientValue_pow L F s n m).symm.trans
    (h'.trans (twistedQuotientValue_pow L F s n' m'))

/-- The value of a localized twisted section obtained from a standard fraction representative. -/
noncomputable def localizedTwistedComparisonFun
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :
    localizedTwistedGlobalSections L F s → nonvanishingOpenSections L F s :=
  fun z ↦ twistedQuotientValue L F s z.1

/-- The localized comparison function sends zero to zero. -/
theorem localizedTwistedComparisonFun_map_zero
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :
    localizedTwistedComparisonFun L F s 0 = 0 := by
  change twistedQuotientValue L F s 0 = 0
  rw [show (0 : LocalizedModule
    (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))
    (RingedSpace.GradedSections.twisted L F)) = LocalizedModule.mk 0 1 from
      (LocalizedModule.zero_mk 1).symm]
  rw [twistedQuotientValue, LocalizedModule.liftOn_mk]
  exact localizedTwistedFractionValue_zero L F s _

/-- The localized comparison function preserves addition. -/
theorem localizedTwistedComparisonFun_map_add
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (x y : localizedTwistedGlobalSections L F s) :
    localizedTwistedComparisonFun L F s (x + y) =
      localizedTwistedComparisonFun L F s x +
        localizedTwistedComparisonFun L F s y :=
  twistedQuotientValue_add L F s x.1 y.1

/-- Global functions enter the homogeneous localization through degree zero. This is the
canonical scalar map `r ↦ r/1`. -/
noncomputable def localizedGlobalFunction
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    RingedSpace.globalSectionsRing X.toRingedSpace →+*
      HomogeneousLocalization.Away (RingedSpace.GradedSections.grading L)
        (degreeOne L s : RingedSpace.GradedSections.ring L) :=
  (HomogeneousLocalization.fromZeroRingHom
    (RingedSpace.GradedSections.grading L)
    (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))).comp
    { toFun := fun r ↦ ⟨algebraMap (RingedSpace.globalSectionsRing X.toRingedSpace)
          (RingedSpace.GradedSections.ring L) r,
        ⟨RingedSpace.GradedSections.scalar L r, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun r t ↦ Subtype.ext (map_mul _ r t)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun r t ↦ Subtype.ext (map_add _ r t) }

/-- The natural global-function action on localized twisted sections is restriction of the
homogeneous-localization action along `r ↦ r/1`. -/
noncomputable instance localizedTwistedGlobalSectionsModule
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :
    Module (RingedSpace.globalSectionsRing X.toRingedSpace)
      (localizedTwistedGlobalSections L F s) :=
  Module.compHom _ (localizedGlobalFunction L s)

/-- Global functions act on sections on the nonvanishing open by restriction. -/
noncomputable instance nonvanishingOpenSectionsModule
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :
    Module (RingedSpace.globalSectionsRing X.toRingedSpace)
      (nonvanishingOpenSections L F s) :=
  RingedSpace.moduleSectionsModuleOnOpenAlong
    (RingedSpace.globalSectionsRing X.toRingedSpace) X.toRingedSpace
    (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
      (RingedSpace.sectionFromTop L s))
    (X.presheaf.map (homOfLE le_top).op).hom F

section ScalarCompatibility

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Global-function scaling of a standard twisted fraction scales its numerator. -/
theorem localizedTwistedMk_smul
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (r : RingedSpace.globalSectionsRing X.toRingedSpace) (n : ℕ)
    (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    r • localizedTwistedMk L F s n m = localizedTwistedMk L F s n (r • m) := by
  classical
  let R := RingedSpace.globalSectionsRing X.toRingedSpace
  let S := RingedSpace.GradedSections.ring L
  let f : S := degreeOne L s
  apply Subtype.ext
  change Localization.mk (algebraMap R S r) (1 : Submonoid.powers f) •
      LocalizedModule.mk
        (DirectSum.lof R ℤ (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i)
          (n : ℤ) m) (Submonoid.pow f n) =
    LocalizedModule.mk
      (DirectSum.lof R ℤ (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i)
        (n : ℤ) (r • m)) (Submonoid.pow f n)
  rw [LocalizedModule.mk_smul_mk, one_mul]
  congr 1
  rw [IsScalarTower.algebraMap_smul S]
  exact ((DirectSum.lof R ℤ (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i)
    (n : ℤ)).map_smul r m).symm

/-- Homogeneous fraction division is linear over global functions, acting through restriction. -/
theorem localizedTwistedFractionValue_smul
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (r : RingedSpace.globalSectionsRing X.toRingedSpace) (n : ℕ)
    (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    localizedTwistedFractionValue L F s n (r • m) = r • localizedTwistedFractionValue L F s n m := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let H := F ⊗ (L ^⊗ (n : ℤ))
  let C := Invertible.nonvanishingTwistContraction L F s n
  let rho := (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  have hid (z : H.val.obj (op U)) : H.val.map (𝟙 (op U)) z = z :=
    ConcreteCategory.congr_hom (H.val.presheaf.map_id (op U)) z
  change C.val.app (op (Over.mk (𝟙 U)))
      (H.val.map (𝟙 (op U)) (H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op (r • m))) =
    rho r • C.val.app (op (Over.mk (𝟙 U)))
      (H.val.map (𝟙 (op U)) (H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op m))
  rw [hid, hid]
  have hr := (H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.map_smul r m
  change H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op (r • m) =
    rho r • H.val.map (homOfLE (show U ≤ ⊤ from le_top)).op m at hr
  rw [hr]
  exact (C.val.app (op (Over.mk (𝟙 U)))).hom.map_smul (rho r) _

/-- Restriction and contraction of a homogeneous fraction commute with global-function
scalars, acting on the target through restriction to the nonvanishing open. -/
theorem localizedTwistedComparisonFun_map_smul
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (r : RingedSpace.globalSectionsRing X.toRingedSpace)
    (z : localizedTwistedGlobalSections L F s) :
    localizedTwistedComparisonFun L F s (r • z) =
      r • localizedTwistedComparisonFun L F s z := by
  obtain ⟨n, m, rfl⟩ := exists_localizedTwistedMk_eq L F s z
  rw [localizedTwistedMk_smul]
  change twistedQuotientValue L F s
      (LocalizedModule.mk
        (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
          (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ) (r • m))
        (Submonoid.pow (degreeOne L s : RingedSpace.GradedSections.ring L) n)) =
    r • twistedQuotientValue L F s
      (LocalizedModule.mk
        (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
          (fun i ↦ RingedSpace.GradedSections.twistedDegree L F i) (n : ℤ) m)
        (Submonoid.pow (degreeOne L s : RingedSpace.GradedSections.ring L) n))
  rw [twistedQuotientValue_pow, twistedQuotientValue_pow]
  exact localizedTwistedFractionValue_smul L F s r n m

end ScalarCompatibility

/-- The canonical comparison from localized twisted global sections to sections on the
nonvanishing open, linear over global functions with their natural actions. -/
noncomputable def localizedTwistedComparison
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) :
    localizedTwistedGlobalSections L F s →ₗ[RingedSpace.globalSectionsRing X.toRingedSpace]
      nonvanishingOpenSections L F s where
  toFun := localizedTwistedComparisonFun L F s
  map_add' := localizedTwistedComparisonFun_map_add L F s
  map_smul' := localizedTwistedComparisonFun_map_smul L F s

/-- The localized comparison evaluates a standard fraction by restriction and contraction with
the canonical nonvanishing trivialization. -/
theorem localizedTwistedComparison_apply_mk
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L F (n : ℤ)) :
    localizedTwistedComparison L F s (localizedTwistedMk L F s n m) =
      localizedTwistedFractionValue L F s n m :=
  twistedQuotientValue_pow L F s n m

/-- The degree-zero homogeneous localization of the section ring. -/
abbrev localizedSectionRing (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :=
  HomogeneousLocalization.Away (RingedSpace.GradedSections.grading L)
    (degreeOne L s : RingedSpace.GradedSections.ring L)

namespace UnitLocalization

/-- The left unitor identifies a nonnegative ring piece with the corresponding unit-twisted
piece. No map from negative degrees into the section ring is asserted to be linear. -/
noncomputable def degreeIso (L : X.Modules) [Invertible L] (n : ℕ) :
    RingedSpace.GradedSections.degree L n ≃+
      RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) (n : ℤ) :=
  let e := RingedSpace.InvertiblePower.natIso L n ≪≫ (λ_ (L ^⊗ (n : ℤ))).symm
  { toFun := e.hom.val.app (op ⊤)
    invFun := e.inv.val.app (op ⊤)
    left_inv := fun x ↦ by
      change ((e.hom ≫ e.inv).val.app (op ⊤)) x = x
      simp
    right_inv := fun x ↦ by
      change ((e.inv ≫ e.hom).val.app (op ⊤)) x = x
      simp
    map_add' := fun x y ↦ map_add (e.hom.val.app (op ⊤)).hom x y }

/-- Convert a homogeneous ring fraction to a unit-twisted module fraction, keeping its
actual denominator. -/
noncomputable def fractionToUnit (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p : HomogeneousLocalization.NumDenSameDeg (RingedSpace.GradedSections.grading L)
      (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))) :
    localizedTwistedGlobalSections L (𝟙_ X.Modules) s :=
  let m := degreeIso L p.deg
    ((DirectSum.InternalGrading.summandEquiv (RingedSpace.GradedSections.degree L) p.deg).symm
      p.num)
  let numerator : twistedGrading L (𝟙_ X.Modules) p.deg :=
    ⟨DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
      (fun i ↦ RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) i)
      (p.deg : ℤ) m, ⟨m, rfl⟩⟩
  ⟨LocalizedModule.mk numerator.1 ⟨p.den, p.den_mem⟩,
    ⟨p.deg, numerator, p.den, p.den_mem, rfl⟩⟩

/-- Conversion of homogeneous numerators respects equality of localized fractions. -/
theorem fractionToUnit_sound (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p q : HomogeneousLocalization.NumDenSameDeg (RingedSpace.GradedSections.grading L)
      (Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L)))
    (h : HomogeneousLocalization.NumDenSameDeg.embedding _ _ p =
      HomogeneousLocalization.NumDenSameDeg.embedding _ _ q) :
    fractionToUnit L s p = fractionToUnit L s q := sorry

end UnitLocalization

/-- The canonical unit bridge, descended from the existing homogeneous fraction quotient. -/
noncomputable def unitLocalizationBridge (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRing L s → localizedTwistedGlobalSections L (𝟙_ X.Modules) s :=
  Quotient.lift (UnitLocalization.fractionToUnit L s)
    (UnitLocalization.fractionToUnit_sound L s)

/-- The explicit unit bridge sends the zero fraction to zero. -/
theorem unitLocalizationBridge_map_zero
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    unitLocalizationBridge L s 0 = 0 := by
  change UnitLocalization.fractionToUnit L s 0 = 0
  apply Subtype.ext
  change LocalizedModule.mk
    (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
      (fun i ↦ RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) i) (0 : ℤ)
      (UnitLocalization.degreeIso L 0
        ((DirectSum.InternalGrading.summandEquiv
          (RingedSpace.GradedSections.degree L) 0).symm 0))) _ = 0
  simp only [map_zero, LocalizedModule.zero_mk]

/-- The standard homogeneous ring fraction `a / s^n`. -/
noncomputable def localizedSectionRingMk (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (a : RingedSpace.GradedSections.degree L n) : localizedSectionRing L s :=
  HomogeneousLocalization.mk
    ⟨n, DirectSum.InternalGrading.summandEquiv (RingedSpace.GradedSections.degree L) n a,
      ⟨(degreeOne L s : RingedSpace.GradedSections.ring L) ^ n,
        by simpa using SetLike.pow_mem_graded n (degreeOne L s).2⟩, ⟨n, rfl⟩⟩

/-- Standard ring fractions exhaust the existing homogeneous localization. -/
theorem exists_localizedSectionRingMk_eq
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (x : localizedSectionRing L s) :
    ∃ n : ℕ, ∃ a : RingedSpace.GradedSections.degree L n,
      x = localizedSectionRingMk L s n a := by
  obtain ⟨n, b, hb, h⟩ := HomogeneousLocalization.Away.mk_surjective
    (RingedSpace.GradedSections.grading L) (degreeOne L s).2 x
  let b' : RingedSpace.GradedSections.grading L n := ⟨b, by simpa using hb⟩
  refine ⟨n, (DirectSum.InternalGrading.summandEquiv
    (RingedSpace.GradedSections.degree L) n).symm b', ?_⟩
  rw [← h]
  apply HomogeneousLocalization.val_injective
  change Localization.mk b _ = Localization.mk
    ((DirectSum.InternalGrading.summandEquiv (RingedSpace.GradedSections.degree L) n)
      ((DirectSum.InternalGrading.summandEquiv
        (RingedSpace.GradedSections.degree L) n).symm b')).1 _
  rw [AddEquiv.apply_symm_apply]

/-- On standard fractions the unit bridge applies the inverse left unitor to the numerator. -/
theorem unitLocalizationBridge_apply_fraction
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (a : RingedSpace.GradedSections.degree L n) :
    unitLocalizationBridge L s (localizedSectionRingMk L s n a) =
      localizedTwistedMk L (𝟙_ X.Modules) s n (UnitLocalization.degreeIso L n a) := by
  apply Subtype.ext
  change LocalizedModule.mk _ _ = LocalizedModule.mk _ _
  congr 1
  exact congrArg (fun x ↦ DirectSum.lof
    (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
    (fun i ↦ RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) i)
    (n : ℤ) (UnitLocalization.degreeIso L n x))
    ((DirectSum.InternalGrading.summandEquiv
      (RingedSpace.GradedSections.degree L) n).symm_apply_apply a)

namespace UnitLocalization

/-- Standard representatives use only nonnegative numerator degrees. -/
abbrev StandardFraction (L : X.Modules) [Invertible L] :=
  Σ n : ℕ, RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) (n : ℤ)

/-- Equality of standard fractions in the existing localized module. -/
def standardSetoid (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Setoid (StandardFraction L) :=
  Setoid.ker (fun p ↦ localizedTwistedMk L (𝟙_ X.Modules) s p.1 p.2)

/-- Apply the forward left unitor to a nonnegative homogeneous numerator, leaving `s^n`
unchanged. This is defined on fractions, never on the entire integer-graded module. -/
noncomputable def fractionToRing (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p : StandardFraction L) : localizedSectionRing L s :=
  localizedSectionRingMk L s p.1 ((degreeIso L p.1).symm p.2)

/-- Convert an ordinary twisted representative back to a ring fraction, keeping its
denominator power and applying the fixed inverse numerator comparison. -/
noncomputable def inverseRepresentative
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p : RingedSpace.GradedSections.twisted L (𝟙_ X.Modules) ×
      Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L)) :
    localizedSectionRing L s := by
  classical
  let n := Submonoid.log p.2
  exact localizedSectionRingMk L s n ((degreeIso L n).symm (p.1 (n : ℤ)))

/-- The explicit inverse numerator formula respects equality of ordinary module fractions. -/
theorem inverseRepresentative_sound
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p q : RingedSpace.GradedSections.twisted L (𝟙_ X.Modules) ×
      Submonoid.powers (degreeOne L s : RingedSpace.GradedSections.ring L))
    (h : p ≈ q) : inverseRepresentative L s p = inverseRepresentative L s q := sorry

/-- Every homogeneous numerator with its displayed denominator exponent has the required
inverse image, without assuming different powers of the denominator are distinct. -/
theorem inverseRepresentative_pow
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) (n : ℤ)) :
    inverseRepresentative L s
      (DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
        (fun i ↦ RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) i) (n : ℤ) m,
        Submonoid.pow (degreeOne L s : RingedSpace.GradedSections.ring L) n) =
      localizedSectionRingMk L s n ((degreeIso L n).symm m) := by
  classical
  let f := degreeOne L s
  let t := Submonoid.pow (f : RingedSpace.GradedSections.ring L) n
  by_cases hz : (f : RingedSpace.GradedSections.ring L) ^ n = 0
  · letI := HomogeneousLocalization.subsingleton
      (RingedSpace.GradedSections.grading L)
      (x := Submonoid.powers (f : RingedSpace.GradedSections.ring L)) ⟨n, hz⟩
    exact Subsingleton.elim _ _
  · have hlog : Submonoid.log t = n := degreeOne_pow_log L s n hz
    change localizedSectionRingMk L s (Submonoid.log t)
      ((degreeIso L (Submonoid.log t)).symm
        ((DirectSum.lof (RingedSpace.globalSectionsRing X.toRingedSpace) ℤ
          (fun i ↦ RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) i)
          (n : ℤ) m) (Submonoid.log t : ℤ))) = _
    rw [hlog]
    simp only [DirectSum.lof_apply]


/-- The inverse numerator conversion respects the fraction relation. -/
theorem fractionToRing_sound (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (p q : StandardFraction L)
    (h : localizedTwistedMk L (𝟙_ X.Modules) s p.1 p.2 =
      localizedTwistedMk L (𝟙_ X.Modules) s q.1 q.2) :
    fractionToRing L s p = fractionToRing L s q := by
  have h' := congrArg
    (fun z : localizedTwistedGlobalSections L (𝟙_ X.Modules) s ↦
      LocalizedModule.liftOn z.1 (inverseRepresentative L s)
        (inverseRepresentative_sound L s)) h
  change LocalizedModule.liftOn (LocalizedModule.mk _ _)
    (inverseRepresentative L s) (inverseRepresentative_sound L s) =
      LocalizedModule.liftOn (LocalizedModule.mk _ _)
        (inverseRepresentative L s) (inverseRepresentative_sound L s) at h'
  rw [LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk] at h'
  exact (inverseRepresentative_pow L s p.1 p.2).symm.trans
    (h'.trans (inverseRepresentative_pow L s q.1 q.2))

/-- The explicit numerator conversion descends to standard fraction classes. -/
noncomputable def standardQuotientToRing (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Quotient (standardSetoid L s) → localizedSectionRing L s :=
  Quotient.lift (fractionToRing L s) (fractionToRing_sound L s)


end UnitLocalization

/-- The inverse bridge is the quotient lift of the explicit inverse numerator formula. -/
noncomputable def unitLocalizationBridgeInv (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedTwistedGlobalSections L (𝟙_ X.Modules) s → localizedSectionRing L s :=
  fun z ↦ LocalizedModule.liftOn z.1 (UnitLocalization.inverseRepresentative L s)
    (UnitLocalization.inverseRepresentative_sound L s)

/-- The inverse bridge preserves the standard denominator by its explicit fraction formula. -/
theorem unitLocalizationBridgeInv_apply_fraction
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (m : RingedSpace.GradedSections.twistedDegree L (𝟙_ X.Modules) (n : ℤ)) :
    unitLocalizationBridgeInv L s (localizedTwistedMk L (𝟙_ X.Modules) s n m) =
      localizedSectionRingMk L s n ((UnitLocalization.degreeIso L n).symm m) := by
  change LocalizedModule.liftOn (LocalizedModule.mk _ _)
    (UnitLocalization.inverseRepresentative L s)
    (UnitLocalization.inverseRepresentative_sound L s) = _
  rw [LocalizedModule.liftOn_mk]
  exact UnitLocalization.inverseRepresentative_pow L s n m

/-- The inverse of the fixed unit bridge is a left inverse. -/
theorem unitLocalizationBridge_left_inv
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Function.LeftInverse (unitLocalizationBridgeInv L s) (unitLocalizationBridge L s) := by
  intro z
  obtain ⟨n, a, rfl⟩ := exists_localizedSectionRingMk_eq L s z
  rw [unitLocalizationBridge_apply_fraction, unitLocalizationBridgeInv_apply_fraction,
    AddEquiv.symm_apply_apply]

/-- The inverse of the fixed unit bridge is a right inverse. -/
theorem unitLocalizationBridge_right_inv
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Function.RightInverse (unitLocalizationBridgeInv L s) (unitLocalizationBridge L s) := by
  intro z
  obtain ⟨n, m, rfl⟩ := exists_localizedTwistedMk_eq L (𝟙_ X.Modules) s z
  rw [unitLocalizationBridgeInv_apply_fraction, unitLocalizationBridge_apply_fraction,
    AddEquiv.apply_symm_apply]

/-- The specified bridge is bijective, as witnessed by the explicit fraction inverse. -/
theorem unitLocalizationBridge_bijective
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Function.Bijective (unitLocalizationBridge L s) :=
  ⟨(unitLocalizationBridge_left_inv L s).injective,
    (unitLocalizationBridge_right_inv L s).surjective⟩

/-- The fixed unit bridge, regarded as a morphism in `Type`, is an isomorphism. -/
theorem unitLocalizationBridge_isIso
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    IsIso (TypeCat.ofHom (unitLocalizationBridge L s)) := by
  exact (CategoryTheory.isIso_iff_bijective _).mpr (unitLocalizationBridge_bijective L s)

/-- The canonical unit bridge with its unique inverse. -/
noncomputable def unitLocalizationEquiv (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRing L s ≃ localizedTwistedGlobalSections L (𝟙_ X.Modules) s where
  toFun := unitLocalizationBridge L s
  invFun := unitLocalizationBridgeInv L s
  left_inv := unitLocalizationBridge_left_inv L s
  right_inv := unitLocalizationBridge_right_inv L s

/-- The tensor-unit sections are canonically the structure-ring sections on the open. -/
noncomputable def nonvanishingUnitSectionsEquiv
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    nonvanishingOpenSections L (𝟙_ X.Modules) s ≃+
      X.presheaf.obj (op (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s))) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let e := RingedSpace.unitIsoTensorUnit X.toRingedSpace
  { toFun := e.inv.val.app (op U)
    invFun := e.hom.val.app (op U)
    left_inv := fun x ↦ by
      change ((e.inv ≫ e.hom).val.app (op U)) x = x
      simp
    right_inv := fun x ↦ by
      change ((e.hom ≫ e.inv).val.app (op U)) x = x
      simp
    map_add' := fun x y ↦ map_add (e.inv.val.app (op U)).hom x y }

/-- The underlying section-ring comparison: the unit bridge, the localized comparison, and
the canonical identification of tensor-unit sections with functions. -/
noncomputable def localizedSectionRingComparisonFun
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRing L s →
      X.presheaf.obj (op (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s))) :=
  nonvanishingUnitSectionsEquiv L s ∘ localizedTwistedComparison L (𝟙_ X.Modules) s ∘
    unitLocalizationBridge L s

/-- The canonical section-ring comparison preserves zero. -/
theorem localizedSectionRingComparisonFun_map_zero
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRingComparisonFun L s 0 = 0 := by
  change nonvanishingUnitSectionsEquiv L s
    (localizedTwistedComparison L (𝟙_ X.Modules) s (unitLocalizationBridge L s 0)) = 0
  rw [unitLocalizationBridge_map_zero, map_zero, map_zero]

/-- The canonical section-ring comparison preserves one. -/
theorem localizedSectionRingComparisonFun_map_one
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRingComparisonFun L s 1 = 1 := sorry

/-- The canonical section-ring comparison preserves addition. -/
theorem localizedSectionRingComparisonFun_map_add
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (a b : localizedSectionRing L s) :
    localizedSectionRingComparisonFun L s (a + b) =
      localizedSectionRingComparisonFun L s a + localizedSectionRingComparisonFun L s b := sorry

/-- The canonical section-ring comparison preserves multiplication. -/
theorem localizedSectionRingComparisonFun_map_mul
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (a b : localizedSectionRing L s) :
    localizedSectionRingComparisonFun L s (a * b) =
      localizedSectionRingComparisonFun L s a * localizedSectionRingComparisonFun L s b := sorry

/-- The canonical ring homomorphism `Γ_*(X,L)_(s) → Γ(X_s,𝒪_X)`. -/
noncomputable def localizedSectionRingComparison
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    localizedSectionRing L s →+*
      X.presheaf.obj (op (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s))) where
  toFun := localizedSectionRingComparisonFun L s
  map_zero' := localizedSectionRingComparisonFun_map_zero L s
  map_one' := localizedSectionRingComparisonFun_map_one L s
  map_add' := localizedSectionRingComparisonFun_map_add L s
  map_mul' := localizedSectionRingComparisonFun_map_mul L s

/-- Restrict the homogeneous numerator `a` to `X_s`, insert the tensor unit by the left
unitor, and contract by the inverse `n`th power of `s`. -/
noncomputable def localizedSectionRingFractionValue
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (a : RingedSpace.GradedSections.degree L n) :
    X.presheaf.obj (op (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
      (RingedSpace.sectionFromTop L s))) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let e := RingedSpace.InvertiblePower.natIso L n ≪≫ (λ_ (L ^⊗ (n : ℤ))).symm
  nonvanishingUnitSectionsEquiv L s <|
    SheafOfModules.sectionsOverEquiv (𝟙_ X.Modules) U <|
      SheafOfModules.sectionsMap
        (Invertible.nonvanishingTwistContraction L (𝟙_ X.Modules) s n) <|
        (SheafOfModules.sectionsOverEquiv ((𝟙_ X.Modules) ⊗ (L ^⊗ (n : ℤ))) U).symm
          (e.hom.val.app (op U)
            (((RingedSpace.TensorPower.sheaf L n).val.map (homOfLE le_top).op).hom a))

/-- The numerator comparison commutes with restriction to the nonvanishing open. -/
theorem localizedSectionRingFractionValue_eq
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (a : RingedSpace.GradedSections.degree L n) :
    localizedSectionRingFractionValue L s n a =
      nonvanishingUnitSectionsEquiv L s
        (localizedTwistedFractionValue L (𝟙_ X.Modules) s n
          (UnitLocalization.degreeIso L n a)) := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let e := RingedSpace.InvertiblePower.natIso L n ≪≫ (λ_ (L ^⊗ (n : ℤ))).symm
  have h := congrArg (fun f ↦ f a) (e.hom.val.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
  exact congrArg (fun t ↦ nonvanishingUnitSectionsEquiv L s
    (SheafOfModules.sectionsOverEquiv (𝟙_ X.Modules) U
      (SheafOfModules.sectionsMap
        (Invertible.nonvanishingTwistContraction L (𝟙_ X.Modules) s n)
        ((SheafOfModules.sectionsOverEquiv ((𝟙_ X.Modules) ⊗ (L ^⊗ (n : ℤ))) U).symm t)))) h

/-- A standard ring fraction `a/s^n` is evaluated by restricting `a` and contracting with
`s^(-n)` via the canonical power trivialization on `X_s`. -/
theorem localizedSectionRingComparison_apply_fraction
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤))
    (n : ℕ) (a : RingedSpace.GradedSections.degree L n) :
    localizedSectionRingComparison L s (localizedSectionRingMk L s n a) =
      localizedSectionRingFractionValue L s n a := by
  rw [localizedSectionRingFractionValue_eq]
  change nonvanishingUnitSectionsEquiv L s
    (localizedTwistedComparison L (𝟙_ X.Modules) s
      (unitLocalizationBridge L s (localizedSectionRingMk L s n a))) = _
  rw [unitLocalizationBridge_apply_fraction, localizedTwistedComparison_apply_mk]

end GradedSections

end AlgebraicGeometry.Scheme.Modules
