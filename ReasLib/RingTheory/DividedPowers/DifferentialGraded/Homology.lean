module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Functor
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Representative
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra

/-!
# Divided powers on homology

This file constructs the descent of compatible divided powers along a surjective morphism from a
positive-acyclic chain DGA. The target is the canonical graded algebra on Mathlib homology modules,
and the induction predicate records the representative formula for every chain-level lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

/-- The nonnegative graded algebra on homology, obtained by forgetting to a strict chain DGA and
then applying the canonical strict-DGA homology functor. -/
@[stacks 09PK "graded homology functor"]
noncomputable def homology (R : Type u) [CommRing R] :
    DividedPowerChainAlgebra.{u, v} R ⥤ NonnegGradedAlgebra.{u, v} R :=
  forgetStrict R ⋙ ChainDGAlgebra.Strict.homology R

/-- The object part of the homology functor is the canonical nonnegative homology algebra. -/
@[simp] theorem homology_obj (A : DividedPowerChainAlgebra.{u, v} R) :
    (homology R).obj A = A.toChainDGAlgebra.homologyNonnegativePart := by
  rfl

/-- The map part of the homology functor is the canonical graded homology homomorphism. -/
@[simp] theorem homology_map {A B : DividedPowerChainAlgebra.{u, v} R} (f : A ⟶ B) :
    (homology R).map f = f.toChainHom.homologyHom := by
  rfl

end DividedPowerChainAlgebra

namespace DividedPowerChainAlgebra.Hom

variable {R : Type u} [CommRing R]
variable {A B : DividedPowerChainAlgebra.{u, v} R}

set_option backward.isDefEq.respectTransparency false in
private theorem homologyEvenClass_apply (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (x : A.nonnegativePart.evenPart)
    (hx : ∀ d : ℕ, ((forget₂ (ModuleCat.{v} R) Ab).map
      (A.toChainComplex.sc (2 * d : ℤ)).g) (x d) = 0) (d : ℕ) :
    A.homologyEvenClassOfCycles x hx d =
      A.homologyπ (2 * d) ((A.toChainComplex.sc (2 * d : ℤ)).cyclesMk (x d) (hx d)) := by
  classical
  letI : DecidableEq ℕ := Classical.decEq ℕ
  letI : ∀ d : ℕ, (y : A.nonnegativePart.piece (2 * d)) → Decidable (y ≠ 0) :=
    fun _ y ↦ Classical.propDecidable (y ≠ 0)
  unfold ChainDGAlgebra.homologyEvenClassOfCycles
  unfold DFinsupp.sum
  rw [DFinsupp.finsetSum_apply]
  rw [Finset.sum_eq_single d]
  · letI : DecidableEq ℕ := instDecidableEqNat
    exact DirectSum.of_eq_same _ _
  · intro b hb hbd
    letI : DecidableEq ℕ := instDecidableEqNat
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbd)
  · intro hd
    have hx0 : x d = 0 := DFinsupp.notMem_support_iff.mp hd
    have hz : (A.toChainComplex.sc (2 * d : ℤ)).cyclesMk (x d) (hx d) = 0 := by
      apply (ModuleCat.mono_iff_injective (A.iCycles (2 * d))).mp inferInstance
      change (A.iCycles (2 * d)).hom _ = (A.iCycles (2 * d)).hom 0
      rw [map_zero]
      exact ((A.toChainComplex.sc (2 * d : ℤ)).i_cyclesMk _ _).trans hx0
    letI : DecidableEq ℕ := instDecidableEqNat
    dsimp only
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [hz]
    exact (A.homologyπ (2 * d)).hom.map_zero

set_option backward.isDefEq.respectTransparency false in
private theorem homologyπ_selectedCycle (A : ChainDGAlgebra.{u, v} R) (n : ℕ)
    (x : A.homologyPiece n) : A.homologyπ n (A.selectedHomologyCycle n x) = x := by
  unfold ChainDGAlgebra.selectedHomologyCycle ChainDGAlgebra.homologyCycleRepresentative
  change (A.homologyπ n).hom (_ - _) = x
  rw [map_sub]
  exact (congrArg₂ (fun a b ↦ a - b) (Function.surjInv_eq _ x)
    (Function.surjInv_eq _ 0)).trans (sub_zero x)

private theorem evenPositiveToEven_apply_succ (A : NonnegGradedAlgebra.{u, v} R) (x : A.evenPositivePart) (d : ℕ) :
    A.evenPositiveToEven x (d + 1) = x d := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    change A.evenPositiveToEven (A.evenPositiveHom i y) (d + 1) = _
    rw [A.evenPositiveToEven_evenPositiveHom]
    by_cases h : d = i
    · subst i
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h]
  | add x y hx hy => simp [hx, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem homologyEvenPositiveClass_apply (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (x : A.nonnegativePart.evenPositivePart)
    (hx : ∀ d : ℕ, ((forget₂ (ModuleCat.{v} R) Ab).map
      (A.toChainComplex.sc (2 * (d + 1) : ℤ)).g) (x d) = 0) (d : ℕ) :
    A.homologyEvenPositiveClassOfCycles x hx d =
      A.homologyπ (2 * (d + 1)) ((A.toChainComplex.sc (2 * (d + 1) : ℤ)).cyclesMk (x d) (hx d)) := by
  classical
  letI : DecidableEq ℕ := Classical.decEq ℕ
  letI : ∀ d : ℕ, (y : A.nonnegativePart.piece (2 * (d + 1))) → Decidable (y ≠ 0) :=
    fun _ y ↦ Classical.propDecidable (y ≠ 0)
  unfold ChainDGAlgebra.homologyEvenPositiveClassOfCycles
  unfold DFinsupp.sum
  rw [DFinsupp.finsetSum_apply]
  rw [Finset.sum_eq_single d]
  · letI : DecidableEq ℕ := instDecidableEqNat
    exact DirectSum.of_eq_same _ _
  · intro b hb hbd
    letI : DecidableEq ℕ := instDecidableEqNat
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbd)
  · intro hd
    have hx0 : x d = 0 := DFinsupp.notMem_support_iff.mp hd
    have hz : (A.toChainComplex.sc (2 * (d + 1) : ℤ)).cyclesMk (x d) (hx d) = 0 := by
      apply (ModuleCat.mono_iff_injective (A.iCycles (2 * (d + 1)))).mp inferInstance
      change (A.iCycles (2 * (d + 1))).hom _ = (A.iCycles (2 * (d + 1))).hom 0
      rw [map_zero]
      exact ((A.toChainComplex.sc (2 * (d + 1) : ℤ)).i_cyclesMk _ _).trans hx0
    letI : DecidableEq ℕ := instDecidableEqNat
    dsimp only
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [hz]
    exact (A.homologyπ (2 * (d + 1))).hom.map_zero

private theorem evenPositiveMap_apply {A B : NonnegGradedAlgebra.{u, v} R} (f : NonnegGradedAlgebra.Hom A B)
    (x : A.evenPositivePart) (d : ℕ) : f.evenPositiveMap x d = f.map (2 * (d + 1)) (x d) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    change f.evenPositiveMap (A.evenPositiveHom i y) d = _
    rw [f.evenPositiveMap_evenPositiveHom]
    by_cases h : d = i
    · subst i
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h]
  | add x y hx hy => simp [hx, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem evenMap_evenPositiveToEven
    {A B : NonnegGradedAlgebra.{u, v} R} (f : NonnegGradedAlgebra.Hom A B)
    (x : A.evenPositivePart) :
    f.evenMap (A.evenPositiveToEven x) = B.evenPositiveToEven (f.evenPositiveMap x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of d y =>
    change f.evenMap (A.evenPositiveToEven (A.evenPositiveHom d y)) =
      B.evenPositiveToEven (f.evenPositiveMap (A.evenPositiveHom d y))
    rw [A.evenPositiveToEven_evenPositiveHom, f.evenMap_evenHom,
      f.evenPositiveMap_evenPositiveHom, B.evenPositiveToEven_evenPositiveHom]
  | add x y hx hy => simp [hx, hy]

private theorem evenPositiveToEven_apply_zero (A : NonnegGradedAlgebra.{u, v} R)
    (x : A.evenPositivePart) : A.evenPositiveToEven x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    change A.evenPositiveToEven (A.evenPositiveHom i y) 0 = _
    rw [A.evenPositiveToEven_evenPositiveHom]
    exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero i).symm
  | add x y hx hy => simp [hx, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem homologyClassOfCycle_zero (A : ChainDGAlgebra.{u, v} R) (i : ℤ)
    (h : ((forget₂ (ModuleCat.{v} R) Ab).map (A.toChainComplex.sc i).g) 0 = 0) :
    A.homologyπ i ((A.toChainComplex.sc i).cyclesMk 0 h) = 0 := by
  have hz : (A.toChainComplex.sc i).cyclesMk 0 h = 0 := by
    apply (ModuleCat.mono_iff_injective (A.iCycles i)).mp inferInstance
    change (A.iCycles i).hom _ = (A.iCycles i).hom 0
    rw [map_zero]
    exact (A.toChainComplex.sc i).i_cyclesMk _ _
  rw [hz]
  exact (A.homologyπ i).hom.map_zero

set_option backward.isDefEq.respectTransparency false in
private theorem homologyClassOfCycle_iCycles (A : ChainDGAlgebra.{u, v} R) (i : ℤ)
    (c : A.cycles i)
    (h : ((forget₂ (ModuleCat.{v} R) Ab).map (A.toChainComplex.sc i).g)
      (A.iCycles i c) = 0) :
    A.homologyπ i ((A.toChainComplex.sc i).cyclesMk (A.iCycles i c) h) =
      A.homologyπ i c := by
  congr 1
  apply (ModuleCat.mono_iff_injective (A.iCycles i)).mp inferInstance
  exact (A.toChainComplex.sc i).i_cyclesMk _ _


set_option backward.isDefEq.respectTransparency false in
private theorem homologyEvenClass_evenHom
    (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (k : ℕ) (y : A.nonnegativePart.piece (2 * k))
    (hx : ∀ d : ℕ, ((forget₂ (ModuleCat.{v} R) Ab).map
      (A.toChainComplex.sc (2 * d : ℤ)).g) (A.nonnegativePart.evenHom k y d) = 0) :
    ∃ z : A.homologyPiece (2 * k),
      A.homologyEvenClassOfCycles (A.nonnegativePart.evenHom k y) hx =
        A.homologyNonnegativePart.evenHom k z := by
  refine ⟨A.homologyEvenClassOfCycles (A.nonnegativePart.evenHom k y) hx k, ?_⟩
  ext d
  rw [homologyEvenClass_apply]
  by_cases h : d = k
  · subst d
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [homologyEvenClass_apply]
    simp only [DirectSum.of_eq_same]
  · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h]
    exact homologyClassOfCycle_zero _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem sc_g_eq_zero_iff (A : ChainDGAlgebra.{u, v} R) (i : ℤ) (y : A.X i) :
    ((forget₂ (ModuleCat.{v} R) Ab).map (A.toChainComplex.sc i).g) y = 0 ↔
      A.d i y = 0 := by
  have hnext : (ComplexShape.down ℤ).next i = i - 1 := by
    apply (ComplexShape.down ℤ).next_eq'
    change (i - 1) + 1 = i
    omega
  change A.toChainComplex.d i ((ComplexShape.down ℤ).next i) y = 0 ↔ _
  rw [hnext]

set_option backward.isDefEq.respectTransparency false in
private theorem castLinearMap_eq_zero (A : ChainDGAlgebra.{u, v} R) {i j : ℤ}
    (h : i = j) (y : A.X i) :
    ChainDGAlgebra.ModuleCat.castLinearMap A h y = 0 ↔ y = 0 := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem positiveEvenDifferential_apply
    (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (x : A.nonnegativePart.evenPositivePart) (d : ℕ) :
    A.positiveEvenDifferential x d = A.positiveEvenDifferentialTerm d (x d) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    change A.positiveEvenDifferential (A.nonnegativePart.evenPositiveHom i y) d = _
    simp only [ChainDGAlgebra.positiveEvenDifferential, DirectSum.toModule_lof,
      LinearMap.comp_apply]
    by_cases h : d = i
    · subst i
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h]
  | add x y hx hy => simp [hx, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem positiveEvenDifferential_eq_zero_iff
    (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (x : A.nonnegativePart.evenPositivePart) :
    A.positiveEvenDifferential x = 0 ↔ ∀ d : ℕ,
      ((forget₂ (ModuleCat.{v} R) Ab).map
        (A.toChainComplex.sc (2 * (d + 1) : ℤ)).g) (x d) = 0 := by
  have hterm (d : ℕ) : A.positiveEvenDifferentialTerm d (x d) = 0 ↔
      ((forget₂ (ModuleCat.{v} R) Ab).map
        (A.toChainComplex.sc (2 * (d + 1) : ℤ)).g) (x d) = 0 := by
    rw [sc_g_eq_zero_iff]
    unfold ChainDGAlgebra.positiveEvenDifferentialTerm
    rw [LinearMap.comp_apply, castLinearMap_eq_zero]
    rfl
  constructor
  · intro h d
    apply (hterm d).mp
    have hd := congrArg (fun y ↦ y d) h
    simpa only [positiveEvenDifferential_apply, DFinsupp.zero_apply] using hd
  · intro h
    ext d
    rw [positiveEvenDifferential_apply]
    exact (hterm d).mpr (h d)

set_option backward.isDefEq.respectTransparency false in
private theorem gamma_isCycle (B : DividedPowerChainAlgebra.{u, v} R) (n : ℕ)
    (z : B.toChainDGAlgebra.nonnegativePart.evenPositivePart)
    (hz : B.toChainDGAlgebra.positiveEvenDifferential z = 0) (d : ℕ) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (B.toChainDGAlgebra.toChainComplex.sc (2 * d : ℤ)).g) (B.gamma n z d) = 0 := by
  cases n with
  | zero =>
    rw [B.gamma.gamma_zero]
    cases d with
    | zero =>
      simp only [NonnegGradedAlgebra.oneEven, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      apply (sc_g_eq_zero_iff _ _ _).mpr
      exact B.toChainDGAlgebra.d_one_eq_zero
    | succ d =>
      simp only [NonnegGradedAlgebra.oneEven, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero d)]
      exact map_zero _
  | succ n =>
    have hgamma : B.gamma (n + 1) z =
        B.toChainDGAlgebra.nonnegativePart.evenPositiveToEven
          (B.gamma.gammaPos (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) z) :=
      B.gamma.gamma_eq_gammaPos (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) z
    rw [hgamma]
    cases d with
    | zero =>
      rw [evenPositiveToEven_apply_zero]
      exact map_zero _
    | succ d =>
      rw [evenPositiveToEven_apply_succ]
      apply (positiveEvenDifferential_eq_zero_iff _ _).mp _ d
      rw [B.compatible.differential_gamma, hz, NonnegGradedAlgebra.evenMulOdd_zero]

/-- A normalized chain-level lift in degree `n` of a target homology class through a
degreewise-surjective divided-power chain-DGA morphism. -/
noncomputable def homologyLiftPiece (f : Hom A B) (hf : f.Surjective) (n : ℕ)
    (x : B.toChainDGAlgebra.homologyPiece n) :
    A.toChainDGAlgebra.nonnegativePiece n :=
  Function.surjInv (hf n)
      (B.toChainDGAlgebra.iCycles n
        (B.toChainDGAlgebra.selectedHomologyCycle n x)) -
    Function.surjInv (hf n)
      (B.toChainDGAlgebra.iCycles n
        (B.toChainDGAlgebra.selectedHomologyCycle n 0))

/-- Mapping a selected chain-level lift to the target gives the normalized selected cycle. -/
theorem map_homologyLiftPiece (f : Hom A B) (hf : f.Surjective) (n : ℕ)
    (x : B.toChainDGAlgebra.homologyPiece n) :
    f.toChainHom.toChainMap.f n (f.homologyLiftPiece hf n x) =
      B.toChainDGAlgebra.iCycles n
        (B.toChainDGAlgebra.selectedHomologyCycle n x) := by
  unfold homologyLiftPiece
  change (f.toChainHom.toChainMap.f n).hom (_ - _) = _
  rw [map_sub]
  calc
    _ = B.toChainDGAlgebra.iCycles n
          (B.toChainDGAlgebra.selectedHomologyCycle n x) -
        B.toChainDGAlgebra.iCycles n
          (B.toChainDGAlgebra.selectedHomologyCycle n 0) :=
      congrArg₂ (fun a b ↦ a - b)
        (Function.surjInv_eq (hf n) _) (Function.surjInv_eq (hf n) _)
    _ = _ := by simp [ChainDGAlgebra.selectedHomologyCycle]

/-- The selected chain-level lift of the zero homology class is zero. -/
@[simp] theorem homologyLiftPiece_zero
    (f : Hom A B) (hf : f.Surjective) (n : ℕ) :
    f.homologyLiftPiece hf n 0 = 0 := by
  exact sub_self _

/-- Lift every homogeneous component of the positive-even homology direct sum to the source
chain algebra. -/
noncomputable def homologyEvenPositiveLift (f : Hom A B) (hf : f.Surjective) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart →
      A.toChainDGAlgebra.nonnegativePart.evenPositivePart :=
  fun x ↦ DFinsupp.mapRange
    (fun d y ↦ f.homologyLiftPiece hf (2 * (d + 1)) y)
    (fun d ↦ f.homologyLiftPiece_zero hf (2 * (d + 1))) x

set_option backward.isDefEq.respectTransparency false in
private theorem mappedLift_isCycle {A B : DividedPowerChainAlgebra.{u, v} R}
    (f : Hom A B) (hf : f.Surjective)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) (d : ℕ) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (B.toChainDGAlgebra.toChainComplex.sc (2 * (d + 1) : ℤ)).g)
      (f.toChainHom.nonnegativePart.evenPositiveMap (f.homologyEvenPositiveLift hf x) d) = 0 := by
  have hmap : f.toChainHom.nonnegativePart.evenPositiveMap
      (f.homologyEvenPositiveLift hf x) d =
      B.toChainDGAlgebra.iCycles (2 * (d + 1) : ℕ)
        (B.toChainDGAlgebra.selectedHomologyCycle (2 * (d + 1)) (x d)) := by
    rw [evenPositiveMap_apply]
    exact f.map_homologyLiftPiece hf (2 * (d + 1)) (x d)
  rw [hmap]
  have h := congrArg
    (fun q : (B.toChainDGAlgebra.toChainComplex.sc (2 * (d + 1) : ℤ)).cycles ⟶
      (B.toChainDGAlgebra.toChainComplex.sc (2 * (d + 1) : ℤ)).X₃ ↦
      q (B.toChainDGAlgebra.selectedHomologyCycle _ (x d)))
    (B.toChainDGAlgebra.toChainComplex.sc (2 * (d + 1) : ℤ)).iCycles_g
  exact h

/-- The target even chain value obtained by lifting a homology input, applying the source
chain-level divided power, and mapping back along `f`. -/
noncomputable def homologyGammaChainValue (f : Hom A B) (hf : f.Surjective) (n : ℕ) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart →
      B.toChainDGAlgebra.nonnegativePart.evenPart :=
  fun x ↦
    f.toChainHom.nonnegativePart.evenMap <|
      A.gamma n (f.homologyEvenPositiveLift hf x)

set_option backward.isDefEq.respectTransparency false in
/-- Every homogeneous component of `homologyGammaChainValue` is a target cycle. -/
theorem homologyGammaChainValue_isCycle
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) (d : ℕ) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (B.toChainDGAlgebra.toChainComplex.sc (2 * d : ℤ)).g)
        (f.homologyGammaChainValue hf n x d) = 0 := by
  unfold homologyGammaChainValue
  rw [f.map_gamma]
  apply gamma_isCycle
  exact (positiveEvenDifferential_eq_zero_iff _ _).mpr (mappedLift_isCycle f hf x)

/-- The explicit total divided-power operation on target homology: lift to the source, apply
the source chain-level divided power, map to the target, and take componentwise cycle classes. -/
noncomputable def homologyGamma
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart →
      B.toChainDGAlgebra.homologyNonnegativePart.evenPart :=
  fun x ↦ B.toChainDGAlgebra.homologyEvenClassOfCycles
    (f.homologyGammaChainValue hf n x)
    (f.homologyGammaChainValue_isCycle hA hf n x)

/-- The target positive-even chain value obtained from the positive-index source divided power. -/
noncomputable def homologyGammaPosChainValue
    (f : Hom A B) (hf : f.Surjective) (n : ℕ+) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart →
      B.toChainDGAlgebra.nonnegativePart.evenPositivePart :=
  fun x ↦
    f.toChainHom.nonnegativePart.evenPositiveMap <|
      A.gamma.gammaPos n (f.homologyEvenPositiveLift hf x)

private theorem homologyGammaChainValue_eq_positive
    (f : Hom A B) (hf : f.Surjective) (n : ℕ+)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGammaChainValue hf n x =
      B.toChainDGAlgebra.nonnegativePart.evenPositiveToEven
        (f.homologyGammaPosChainValue hf n x) := by
  unfold homologyGammaChainValue homologyGammaPosChainValue
  rw [A.gamma.gamma_eq_gammaPos, evenMap_evenPositiveToEven]

set_option backward.isDefEq.respectTransparency false in
/-- Every homogeneous component of `homologyGammaPosChainValue` is a target cycle. -/
theorem homologyGammaPosChainValue_isCycle
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ+)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) (d : ℕ) :
    ((forget₂ (ModuleCat.{v} R) Ab).map
      (B.toChainDGAlgebra.toChainComplex.sc (2 * (d + 1) : ℤ)).g)
        (f.homologyGammaPosChainValue hf n x d) = 0 := by
  have h := f.homologyGammaChainValue_isCycle hA hf n x (d + 1)
  simpa only [homologyGammaChainValue_eq_positive, evenPositiveToEven_apply_succ,
    Int.natCast_add, Int.natCast_one] using h

/-- The explicit positive-index divided-power operation on target homology, retaining its
positive-even codomain. -/
noncomputable def homologyGammaPos
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ+) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart →
      B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart :=
  fun x ↦ B.toChainDGAlgebra.homologyEvenPositiveClassOfCycles
    (f.homologyGammaPosChainValue hf n x)
    (f.homologyGammaPosChainValue_isCycle hA hf n x)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit total and positive-index homology operations agree after inclusion. -/
theorem homologyGamma_eq_homologyGammaPos
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ+)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf n x =
      B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveToEven
        (f.homologyGammaPos hA hf n x) := by
  ext d
  cases d with
  | zero =>
    rw [evenPositiveToEven_apply_zero]
    change B.toChainDGAlgebra.homologyEvenClassOfCycles _ _ 0 = 0
    rw [homologyEvenClass_apply]
    simp only [homologyGammaChainValue_eq_positive, evenPositiveToEven_apply_zero]
    exact homologyClassOfCycle_zero _ _ _
  | succ d =>
    rw [evenPositiveToEven_apply_succ]
    change B.toChainDGAlgebra.homologyEvenClassOfCycles _ _ (d + 1) =
      B.toChainDGAlgebra.homologyEvenPositiveClassOfCycles _ _ d
    rw [homologyEvenClass_apply, homologyEvenPositiveClass_apply]
    simp only [homologyGammaChainValue_eq_positive, evenPositiveToEven_apply_succ]; rfl


set_option backward.isDefEq.respectTransparency false in
/-- The explicit homology divided power of a homogeneous class has the expected degree. -/
theorem homologyGamma_degree
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n d : ℕ)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.piece (2 * (d + 1))) :
    ∃ y : B.toChainDGAlgebra.homologyNonnegativePart.piece
        (2 * (n * (d + 1))),
      f.homologyGamma hA hf n
          (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d x) =
        B.toChainDGAlgebra.homologyNonnegativePart.evenHom (n * (d + 1)) y := by
  have hlift : f.homologyEvenPositiveLift hf
      (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d x) =
      A.toChainDGAlgebra.nonnegativePart.evenPositiveHom d
        (f.homologyLiftPiece hf (2 * (d + 1)) x) := by
    exact DFinsupp.mapRange_single
  obtain ⟨y, hy⟩ := A.gamma.gamma_degree n d (f.homologyLiftPiece hf (2 * (d + 1)) x)
  have hchain : f.homologyGammaChainValue hf n
      (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d x) =
      B.toChainDGAlgebra.nonnegativePart.evenHom (n * (d + 1))
        (f.toChainHom.nonnegativePart.map (2 * (n * (d + 1))) y) := by
    unfold homologyGammaChainValue
    rw [hlift, hy, NonnegGradedAlgebra.Hom.evenMap_evenHom]
  have h (z : B.toChainDGAlgebra.nonnegativePart.evenPart)
      (hz : ∀ e : ℕ, ((forget₂ (ModuleCat.{v} R) Ab).map
        (B.toChainDGAlgebra.toChainComplex.sc (2 * e : ℤ)).g) (z e) = 0)
      (heq : z = B.toChainDGAlgebra.nonnegativePart.evenHom (n * (d + 1))
        (f.toChainHom.nonnegativePart.map (2 * (n * (d + 1))) y)) :
      ∃ w : B.toChainDGAlgebra.homologyPiece (2 * (n * (d + 1))),
        B.toChainDGAlgebra.homologyEvenClassOfCycles z hz =
          B.toChainDGAlgebra.homologyNonnegativePart.evenHom (n * (d + 1)) w := by
    subst z
    exact homologyEvenClass_evenHom _ _ _ hz
  exact h _ _ hchain


set_option backward.isDefEq.respectTransparency false in
/-- The first explicit homology divided power is the positive-even inclusion. -/
theorem homologyGamma_one
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf 1 x =
      B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveToEven x := by
  have hchain : f.homologyGammaChainValue hf 1 x =
      B.toChainDGAlgebra.nonnegativePart.evenPositiveToEven
        (f.toChainHom.nonnegativePart.evenPositiveMap (f.homologyEvenPositiveLift hf x)) := by
    unfold homologyGammaChainValue
    rw [A.gamma.gamma_one, evenMap_evenPositiveToEven]
  ext d
  cases d with
  | zero =>
    rw [evenPositiveToEven_apply_zero]
    change B.toChainDGAlgebra.homologyEvenClassOfCycles _ _ 0 = 0
    rw [homologyEvenClass_apply]
    simp only [hchain, evenPositiveToEven_apply_zero]
    exact homologyClassOfCycle_zero _ _ _
  | succ d =>
    rw [evenPositiveToEven_apply_succ]
    change B.toChainDGAlgebra.homologyEvenClassOfCycles _ _ (d + 1) = x d
    rw [homologyEvenClass_apply]
    simp only [hchain, evenPositiveToEven_apply_succ, evenPositiveMap_apply]
    change B.toChainDGAlgebra.homologyπ _
      ((B.toChainDGAlgebra.toChainComplex.sc _).cyclesMk
        (f.toChainHom.toChainMap.f _ (f.homologyLiftPiece hf _ (x d))) _) = x d
    simp only [f.map_homologyLiftPiece, homologyClassOfCycle_iCycles]
    exact homologyπ_selectedCycle _ _ _


set_option backward.isDefEq.respectTransparency false in
/-- The zeroth explicit homology divided power is the graded unit. -/
theorem homologyGamma_zero
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf 0 x =
      B.toChainDGAlgebra.homologyNonnegativePart.oneEven := by
  have hchain : f.homologyGammaChainValue hf 0 x =
      B.toChainDGAlgebra.nonnegativePart.oneEven := by
    unfold homologyGammaChainValue
    rw [A.gamma.gamma_zero]
    change f.toChainHom.nonnegativePart.evenMap
      (A.toChainDGAlgebra.nonnegativePart.evenHom 0 A.toChainDGAlgebra.one) = _
    rw [NonnegGradedAlgebra.Hom.evenMap_evenHom]
    exact congrArg (B.toChainDGAlgebra.nonnegativePart.evenHom 0) f.toChainHom.map_one
  ext d
  change B.toChainDGAlgebra.homologyEvenClassOfCycles _ _ d = _
  rw [homologyEvenClass_apply]
  cases d with
  | zero =>
    simp only [hchain, NonnegGradedAlgebra.oneEven, DirectSum.lof_eq_of,
      DirectSum.of_eq_same]
    change B.toChainDGAlgebra.homologyπ 0
      ((B.toChainDGAlgebra.toChainComplex.sc 0).cyclesMk B.toChainDGAlgebra.one _) =
      B.toChainDGAlgebra.homologyOne
    congr 1
  | succ d =>
    simp only [hchain, NonnegGradedAlgebra.oneEven, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero d)]
    exact homologyClassOfCycle_zero _ _ _


/-- Multiplication of explicit homology divided powers uses the binomial coefficient. -/
theorem homologyGamma_mul
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n m : ℕ)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    B.toChainDGAlgebra.homologyNonnegativePart.evenMul
        (f.homologyGamma hA hf n x) (f.homologyGamma hA hf m x) =
      Nat.choose (n + m) n • f.homologyGamma hA hf (n + m) x := sorry

/-- Explicit homology divided powers satisfy the even-factor multiplication law. -/
theorem homologyGamma_evenMul
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPart)
    (y : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf n
        (B.toChainDGAlgebra.homologyNonnegativePart.evenMulPositive x y) =
      B.toChainDGAlgebra.homologyNonnegativePart.evenMul
        (B.toChainDGAlgebra.homologyNonnegativePart.evenPow x n)
        (f.homologyGamma hA hf n y) := sorry

/-- Higher explicit homology divided powers vanish on products of homogeneous odd classes. -/
theorem homologyGamma_oddMul
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) {n : ℕ} (hn : 1 < n) (i j : ℕ)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.piece (2 * i + 1))
    (y : B.toChainDGAlgebra.homologyNonnegativePart.piece (2 * j + 1)) :
    f.homologyGamma hA hf n
        (B.toChainDGAlgebra.homologyNonnegativePart.oddMulTerm i j x y) = 0 := sorry

/-- Explicit homology divided powers turn sums into antidiagonal convolutions. -/
theorem homologyGamma_add
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ)
    (x y : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf n (x + y) =
      (Finset.antidiagonal n).sum fun ij ↦
        B.toChainDGAlgebra.homologyNonnegativePart.evenMul
          (f.homologyGamma hA hf ij.1 x)
          (f.homologyGamma hA hf ij.2 y) := sorry

/-- Iterated explicit homology divided powers use the canonical composition coefficient. -/
theorem homologyGamma_comp
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) (n : ℕ) (m : ℕ+)
    (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
    f.homologyGamma hA hf n (f.homologyGammaPos hA hf m x) =
      Nat.uniformBell n m • f.homologyGamma hA hf (n * (m : ℕ)) x := sorry

/-- Lemma 23.6.6 (Tag 09PK), canonical datum: the explicit divided powers induced on target
homology by a surjective map from a positive-acyclic divided-power chain algebra. -/
@[stacks 09PK "canonical induced divided powers on homology"]
noncomputable def dividedPowersOnHomology
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart where
  gamma := f.homologyGamma hA hf
  gammaPos := f.homologyGammaPos hA hf
  gamma_eq_gammaPos := f.homologyGamma_eq_homologyGammaPos hA hf
  gamma_degree := f.homologyGamma_degree hA hf
  gamma_one := f.homologyGamma_one hA hf
  gamma_zero := f.homologyGamma_zero hA hf
  gamma_mul := f.homologyGamma_mul hA hf
  gamma_evenMul := f.homologyGamma_evenMul hA hf
  gamma_oddMul := f.homologyGamma_oddMul hA hf
  gamma_add := f.homologyGamma_add hA hf
  gamma_comp := f.homologyGamma_comp hA hf

/-- A divided-power structure on `H(B)` is induced by `f : A ⟶ B` when every positive-even
homology class can be computed by lifting a cycle to `A`, applying the chain-level divided power,
and taking its image class in `B`. Requiring the formula for every lift records independence of
all representative choices. -/
def IsInducedOnHomology (f : Hom A B)
    (gammaH : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart) : Prop :=
  ∀ (n d : ℕ) (x : B.toChainDGAlgebra.cycles (2 * (d + 1) : ℕ))
    (y : A.toChainDGAlgebra.nonnegativePiece (2 * (d + 1))),
    f.toChainHom.toChainMap.f (2 * (d + 1)) y = B.toChainDGAlgebra.iCycles _ x →
      ∃ w : B.toChainDGAlgebra.cycles (2 * (n * (d + 1)) : ℕ),
        B.toChainDGAlgebra.iCycles _ w =
            f.toChainHom.toChainMap.f (2 * (n * (d + 1)))
              (A.gamma.gammaPiece n d y) ∧
          gammaH n
              (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d
                (B.toChainDGAlgebra.homologyπ _ x)) =
            B.toChainDGAlgebra.homologyNonnegativePart.evenHom (n * (d + 1))
              (B.toChainDGAlgebra.homologyπ _ w)

/-- The explicit divided-power datum satisfies the representative formula characterizing the
structure induced by `f`. -/
theorem dividedPowersOnHomology_isInduced
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) :
    f.IsInducedOnHomology (f.dividedPowersOnHomology hA hf) := sorry

/-- The induced-structure predicate exposes the class formula for any chosen chain-level lift. -/
theorem IsInducedOnHomology.exists_cycleRepresentative
    {f : Hom A B}
    {gammaH : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart}
    (h : f.IsInducedOnHomology gammaH)
    (n d : ℕ) (x : B.toChainDGAlgebra.cycles (2 * (d + 1) : ℕ))
    (y : A.toChainDGAlgebra.nonnegativePiece (2 * (d + 1)))
    (hy : f.toChainHom.toChainMap.f (2 * (d + 1)) y =
      B.toChainDGAlgebra.iCycles _ x) :
    ∃ w : B.toChainDGAlgebra.cycles (2 * (n * (d + 1)) : ℕ),
      B.toChainDGAlgebra.iCycles _ w =
          f.toChainHom.toChainMap.f (2 * (n * (d + 1)))
            (A.gamma.gammaPiece n d y) ∧
        gammaH n
            (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d
              (B.toChainDGAlgebra.homologyπ _ x)) =
          B.toChainDGAlgebra.homologyNonnegativePart.evenHom (n * (d + 1))
            (B.toChainDGAlgebra.homologyπ _ w) := by
  exact h n d x y hy

set_option backward.isDefEq.respectTransparency false in
/-- The representative formula determines the induced operations uniquely for a surjective map. -/
theorem IsInducedOnHomology.unique_of_surjective (f : Hom A B) (hf : f.Surjective)
    {gammaH deltaH : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart}
    (hgamma : f.IsInducedOnHomology gammaH)
    (hdelta : f.IsInducedOnHomology deltaH) : gammaH = deltaH := by
  have homogeneous (n d : ℕ)
      (z : B.toChainDGAlgebra.homologyPiece (2 * (d + 1))) :
      gammaH n (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d z) =
        deltaH n (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d z) := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
      (B.toChainDGAlgebra.homologyπ (2 * (d + 1) : ℕ))).mp inferInstance z
    obtain ⟨y, hy⟩ := hf (2 * (d + 1) : ℕ) (B.toChainDGAlgebra.iCycles _ x)
    obtain ⟨w, hw, hgw⟩ := hgamma n d x y hy
    obtain ⟨w', hw', hdw⟩ := hdelta n d x y hy
    have heq : w = w' :=
      (ModuleCat.mono_iff_injective (B.toChainDGAlgebra.iCycles _)).mp
        inferInstance (hw.trans hw'.symm)
    exact hgw.trans ((congrArg (fun w ↦
      B.toChainDGAlgebra.homologyNonnegativePart.evenHom (n * (d + 1))
        (B.toChainDGAlgebra.homologyπ _ w)) heq).trans hdw.symm)
  suffices h : ∀ n x, gammaH n x = deltaH n x by
    have hleft (x : B.toChainDGAlgebra.homologyNonnegativePart.evenPositivePart) :
        B.toChainDGAlgebra.homologyNonnegativePart.evenToEvenPositive
          (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveToEven x) = x := by
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of d z =>
        change B.toChainDGAlgebra.homologyNonnegativePart.evenToEvenPositive
          (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveToEven
            (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d z)) = _
        have hi : B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveToEven
            (B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d z) =
            B.toChainDGAlgebra.homologyNonnegativePart.evenHom (d + 1) z :=
          DirectSum.toModule_lof R
            (M := fun d ↦ B.toChainDGAlgebra.homologyNonnegativePart.piece (2 * (d + 1)))
            (φ := fun d ↦ B.toChainDGAlgebra.homologyNonnegativePart.evenHom (d + 1)) d z
        rw [hi]
        exact DirectSum.toModule_lof R
          (M := fun d ↦ B.toChainDGAlgebra.homologyNonnegativePart.piece (2 * d))
          (φ := fun
            | 0 => 0
            | d + 1 => B.toChainDGAlgebra.homologyNonnegativePart.evenPositiveHom d)
          (d + 1) z
      | add x y hx hy => simp only [map_add, hx, hy]
    have hg : gammaH.gamma = deltaH.gamma := funext fun n ↦ funext fun x ↦ h n x
    have hp : gammaH.gammaPos = deltaH.gammaPos := by
      funext n x
      apply Function.LeftInverse.injective hleft
      exact (gammaH.gamma_eq_gammaPos n x).symm.trans
        ((h n x).trans (deltaH.gamma_eq_gammaPos n x))
    cases gammaH
    cases deltaH
    cases hg
    cases hp
    rfl
  intro n x
  suffices h : ∀ m, gammaH m x = deltaH m x from h n
  induction x using DirectSum.induction_on with
  | zero =>
    intro m
    simpa only [NonnegGradedAlgebra.evenPositiveHom, DirectSum.lof_eq_of,
      map_zero] using homogeneous m 0 0
  | of d z =>
    exact fun m ↦ homogeneous m d z
  | add x y hx hy =>
    intro m
    rw [gammaH.gamma_add, deltaH.gamma_add]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [hx, hy]

/-- The existence-and-uniqueness form of the canonical `09PK` divided-power datum on `H(B)`. -/
theorem existsUnique_dividedPowersOnHomology
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) :
    ∃! gammaH : NonnegGradedAlgebra.DividedPowers
        B.toChainDGAlgebra.homologyNonnegativePart,
      f.IsInducedOnHomology gammaH := by
  refine ⟨f.dividedPowersOnHomology hA hf, f.dividedPowersOnHomology_isInduced hA hf, ?_⟩
  intro gammaH hgamma
  exact IsInducedOnHomology.unique_of_surjective f hf hgamma
    (f.dividedPowersOnHomology_isInduced hA hf)

/-- Every divided-power structure satisfying the induced representative formula is the explicit
canonical structure `dividedPowersOnHomology`. -/
theorem eq_dividedPowersOnHomology
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective)
    {gammaH : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart}
    (hgamma : f.IsInducedOnHomology gammaH) :
    gammaH = f.dividedPowersOnHomology hA hf := by
  exact (f.existsUnique_dividedPowersOnHomology hA hf).unique hgamma
    (f.dividedPowersOnHomology_isInduced hA hf)

/-- Under the hypotheses of `09PK`, an induced divided-power structure exists on `H(B)`. -/
theorem exists_dividedPowersOnHomology
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective) :
    ∃ gammaH : NonnegGradedAlgebra.DividedPowers
        B.toChainDGAlgebra.homologyNonnegativePart,
      f.IsInducedOnHomology gammaH := by
  exact ⟨f.dividedPowersOnHomology hA hf, f.dividedPowersOnHomology_isInduced hA hf⟩

/-- The divided-power structure induced on homology by a fixed surjective positive-acyclic source
is unique. -/
theorem dividedPowersOnHomology_unique
    (f : Hom A B) (hA : A.toChainDGAlgebra.PositiveHomologyVanishes)
    (hf : f.Surjective)
    {gammaH deltaH : NonnegGradedAlgebra.DividedPowers
      B.toChainDGAlgebra.homologyNonnegativePart}
    (hgamma : f.IsInducedOnHomology gammaH)
    (hdelta : f.IsInducedOnHomology deltaH) :
    gammaH = deltaH := by
  exact IsInducedOnHomology.unique_of_surjective f hf hgamma hdelta

end DividedPowerChainAlgebra.Hom
