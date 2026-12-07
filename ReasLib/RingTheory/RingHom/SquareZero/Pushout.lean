module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.Split

/-!
# Pushout of a square-zero A-algebra extension along a coefficient map

Given 0 → M → B' → B → 0 and c : M →ₗ[B] N, the coefficient pushout constructs
B'_1 = (N × B')/M with M antidiagonally embedded, as a square-zero
A-algebra extension of B by N.
-/

@[expose] public section

noncomputable section

universe u

open TrivSqZeroExt

namespace RingHom.SquareZeroExtension

variable {A B M N : Type u}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

-- Local instance justification (instance diamond): `TrivSqZeroExt.commRing` needs `Module Bᵐᵒᵖ N`; a global opposite-module instance on raw types diamonds.
local instance : Module Bᵐᵒᵖ N := moduleMulOpposite B N
-- Local instance justification (instance diamond): `TrivSqZeroExt.commRing` needs `IsCentralScalar B N`; a global centrality instance on raw types diamonds.
local instance : IsCentralScalar B N := isCentralScalar_of_commRing B N

/-- The ring N × B' as the fibre product of `(TrivSqZeroExt.fstHom B B N).toRingHom` and B' → B. -/
def pushoutProduct
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    Subring (TrivSqZeroExt B N × SB.carrier) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  (TrivSqZeroExt.fstHom B B N).toRingHom.pullback SB.toB

/-- Membership in `pushoutProduct` is the fibre-product condition on N ⊕ B and B'. -/
theorem mem_pushoutProduct
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M))
    {x :
      -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
      letI := SB.commRing
      TrivSqZeroExt B N × SB.carrier} :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    x ∈ pushoutProduct (N := N) SB ↔ (TrivSqZeroExt.fstHom B B N).toRingHom x.1 = SB.toB x.2 := Iff.rfl

/-- The antidiagonal generator (inr (c m), -inclusion m) of M in N × B'. -/
def pushoutAntidiagonalGen (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) (m : M) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
    letI := SB.isSquareZero
    pushoutProduct (N := N) SB :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
  letI := SB.isSquareZero
  ⟨(inr (c m), -Solution.inclusion (RingHom.id A) (zeroKernelMap A B M) SB m), by
    change 0 = SB.toB (-val (SB.kernelEquiv.symm m))
    rw [map_neg, show SB.toB (val (SB.kernelEquiv.symm m)) = 0 from
      (SB.kernelEquiv.symm m).property, neg_zero]⟩

/-- The antidiagonal generator is the pair (inr (c m), -inclusion m). -/
theorem pushoutAntidiagonalGen_apply (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) (m : M) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
    letI := SB.isSquareZero
    (pushoutAntidiagonalGen c SB m).1 =
      (inr (c m), -Solution.inclusion (RingHom.id A) (zeroKernelMap A B M) SB m) := rfl

/-- The antidiagonal ideal of M in N × B'. -/
def pushoutAntidiagonal (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
    letI := SB.isSquareZero
    Ideal (pushoutProduct (N := N) SB) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
  letI := SB.isSquareZero
  Ideal.span (Set.range (pushoutAntidiagonalGen c SB))

/-- An element belongs to the antidiagonal ideal exactly when it is an
antidiagonal generator, so the ideal is the antidiagonal image of the coefficient module. -/
theorem mem_pushoutAntidiagonal_iff (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M))
    (x :
      -- Local instance justification (defeq pin): the fibre product uses the supplied SB.commRing.
      letI := SB.commRing
      pushoutProduct (N := N) SB) :
    -- Local instance justification (defeq pin): ideal membership uses the supplied SB.commRing.
    letI := SB.commRing
    -- Local instance justification (defeq pin): the antidiagonal inclusion uses the supplied SB.isSquareZero.
    letI := SB.isSquareZero
    x ∈ pushoutAntidiagonal c SB ↔ ∃ m : M, pushoutAntidiagonalGen c SB m = x := by
  letI := SB.commRing
  letI := SB.isSquareZero
  have hzero : pushoutAntidiagonalGen c SB 0 = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · change inr (c 0) = 0
      simp
    · change -val (SB.kernelEquiv.symm 0) = 0
      rw [map_zero]
      change -(0 : SB.carrier) = 0
      exact neg_zero
  have hadd (m n : M) : pushoutAntidiagonalGen c SB (m + n) =
      pushoutAntidiagonalGen c SB m + pushoutAntidiagonalGen c SB n := by
    apply Subtype.ext
    apply Prod.ext
    · change inr (c (m + n)) = inr (c m) + inr (c n)
      simp [inr_add]
    · change -val (SB.kernelEquiv.symm (m + n)) =
        -val (SB.kernelEquiv.symm m) + -val (SB.kernelEquiv.symm n)
      rw [map_add]
      exact neg_add _ _
  have hmul (r : pushoutProduct (N := N) SB) (m : M) :
      pushoutAntidiagonalGen c SB (SB.toB r.1.2 • m) = r * pushoutAntidiagonalGen c SB m := by
    apply Subtype.ext
    apply Prod.ext
    · apply TrivSqZeroExt.ext
      · change 0 = TrivSqZeroExt.fst r.1.1 * 0
        simp
      · change c (SB.toB r.1.2 • m) =
          TrivSqZeroExt.fst r.1.1 • c m + MulOpposite.op (0 : B) • TrivSqZeroExt.snd r.1.1
        rw [map_smul, show TrivSqZeroExt.fst r.1.1 = SB.toB r.1.2 from r.property]
        simp
    · change -val (SB.kernelEquiv.symm (SB.toB r.1.2 • m)) =
        r.1.2 * -val (SB.kernelEquiv.symm m)
      rw [SB.kernelEquiv.symm.map_smul]
      have h : val (SB.toB r.1.2 • SB.kernelEquiv.symm m) =
          r.1.2 * val (SB.kernelEquiv.symm m) := by
        change Quotient.out ((SB.toB.quotientKerEquivOfSurjective
            (IsSquareZeroExtension.surjective (f := SB.toB))).symm (SB.toB r.1.2)) *
            val (SB.kernelEquiv.symm m) = _
        rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
        exact out_mul_kernel SB.toB r.1.2 (SB.kernelEquiv.symm m)
      rw [h, mul_neg]
  constructor
  · intro hx
    change x ∈ Ideal.span (Set.range (pushoutAntidiagonalGen c SB)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0, hzero⟩
    | add y z hy hz ihy ihz =>
      obtain ⟨m, rfl⟩ := ihy
      obtain ⟨n, rfl⟩ := ihz
      exact ⟨m + n, hadd m n⟩
    | smul r y hy ih =>
      obtain ⟨m, rfl⟩ := ih
      exact ⟨SB.toB r.1.2 • m, hmul r m⟩
  · rintro ⟨m, rfl⟩
    exact Ideal.subset_span ⟨m, rfl⟩

/-- The class of `(inr n, 0)` in N × B'. -/
def pushoutInr (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) (n : N) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    pushoutProduct (N := N) SB :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  ⟨(inr n, 0), by
    change 0 = SB.toB 0
    exact (map_zero SB.toB).symm⟩

/-- `pushoutInr n` is the pair `(inr n, 0)`. -/
theorem pushoutInr_apply (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) (n : N) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    (pushoutInr c SB n).1 = (inr n, 0) := rfl

/-- The coefficient inclusion into the pushout quotient is injective. -/
theorem pushoutInr_quotient_injective (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    letI := SB.commRing
    letI := SB.isSquareZero
    Function.Injective (fun n ↦ Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB n)) := by
  letI := SB.commRing
  letI := SB.isSquareZero
  intro n n' h
  obtain ⟨m, hm⟩ := (mem_pushoutAntidiagonal_iff c SB _).mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h)
  have hz : SB.kernelEquiv.symm m = 0 := by
    apply Subtype.ext
    change val (SB.kernelEquiv.symm m) = 0
    have hs := congrArg (fun x : pushoutProduct (N := N) SB ↦ x.1.2) hm
    change -val (SB.kernelEquiv.symm m) = 0 - 0 at hs
    exact neg_eq_zero.mp (by simpa using hs)
  have hm0 : m = 0 := SB.kernelEquiv.symm.injective (by simpa using hz)
  subst m
  have hs := congrArg (fun x : pushoutProduct (N := N) SB ↦ TrivSqZeroExt.snd x.1.1) hm
  change c 0 = n - n' at hs
  exact sub_eq_zero.mp (by simpa using hs.symm)

/-- A pair over zero has the same class as its coefficient coordinate. -/
theorem pushoutInr_quotient_coordinate (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M))
    (x : letI := SB.commRing; pushoutProduct (N := N) SB)
    (hx : letI := SB.commRing; SB.toB x.1.2 = 0) :
    letI := SB.commRing
    letI := SB.isSquareZero
    Ideal.Quotient.mk (pushoutAntidiagonal c SB)
        (pushoutInr c SB (TrivSqZeroExt.snd x.1.1 + c (SB.kernelEquiv (ofMem hx)))) =
      Ideal.Quotient.mk (pushoutAntidiagonal c SB) x := by
  letI := SB.commRing
  letI := SB.isSquareZero
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply (mem_pushoutAntidiagonal_iff c SB _).mpr
  refine ⟨SB.kernelEquiv (ofMem hx), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply TrivSqZeroExt.ext
    · change 0 = 0 - TrivSqZeroExt.fst x.1.1
      rw [show TrivSqZeroExt.fst x.1.1 = 0 from x.property.trans hx]
      simp
    · change c (SB.kernelEquiv (ofMem hx)) =
        TrivSqZeroExt.snd x.1.1 + c (SB.kernelEquiv (ofMem hx)) - TrivSqZeroExt.snd x.1.1
      abel
  · change -val (SB.kernelEquiv.symm (SB.kernelEquiv (ofMem hx))) = 0 - x.1.2
    rw [LinearEquiv.symm_apply_apply]
    change -x.1.2 = 0 - x.1.2
    exact (zero_sub _).symm


/-- Pushout of 0 → M → B' → B → 0 along c : M →ₗ[B] N, as a square-zero
A-algebra extension of B by N. The middle ring is (N × B')/M. -/
def pushoutAlong (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    Solution (B := B) (N := N) (RingHom.id A) (zeroKernelMap A B N) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
  letI := SB.isSquareZero
  let fromA' :=
    (Ideal.Quotient.mk (pushoutAntidiagonal c SB)).comp
      (RingHom.codRestrict
        (RingHom.prod ((inlHom B N).comp (algebraMap A B)) SB.fromA')
        (pushoutProduct (N := N) SB) (fun a ↦ by
          change algebraMap A B a = SB.toB (SB.fromA' a)
          exact (DFunLike.congr_fun SB.comm_right a).symm))
  let toB :=
    Ideal.Quotient.lift (pushoutAntidiagonal c SB)
      (SB.toB.comp (RingHom.pullbackSnd (TrivSqZeroExt.fstHom B B N).toRingHom SB.toB)) (by
        intro x hx
        obtain ⟨m, rfl⟩ := (mem_pushoutAntidiagonal_iff c SB x).mp hx
        change SB.toB (-val (SB.kernelEquiv.symm m)) = 0
        rw [map_neg, show SB.toB (val (SB.kernelEquiv.symm m)) = 0 from
          (SB.kernelEquiv.symm m).property, neg_zero])
  -- Local instance justification (defeq pin): the explicitly specified quotient projection carries the square-zero laws required by Solution.of.
  letI : toB.IsSquareZeroExtension := ⟨by
    intro b
    obtain ⟨a, ha⟩ := IsSquareZeroExtension.surjective (f := SB.toB) b
    refine ⟨Ideal.Quotient.mk (pushoutAntidiagonal c SB)
      ⟨(inl (SB.toB a), a), rfl⟩, ?_⟩
    exact ha, by
    apply le_antisymm _ bot_le
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.mem_bot.mpr
    change SB.toB x.1.2 = 0 at hx
    change SB.toB y.1.2 = 0 at hy
    have hxy : x * y = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · apply TrivSqZeroExt.ext
        · change TrivSqZeroExt.fst x.1.1 * TrivSqZeroExt.fst y.1.1 = 0
          rw [show TrivSqZeroExt.fst x.1.1 = 0 from x.property.trans hx, zero_mul]
        · change TrivSqZeroExt.fst x.1.1 • TrivSqZeroExt.snd y.1.1 +
            MulOpposite.op (TrivSqZeroExt.fst y.1.1) • TrivSqZeroExt.snd x.1.1 = 0
          rw [show TrivSqZeroExt.fst x.1.1 = 0 from x.property.trans hx,
            show TrivSqZeroExt.fst y.1.1 = 0 from y.property.trans hy]
          simp
      · change x.1.2 * y.1.2 = 0
        have h := Ideal.mul_mem_mul (show x.1.2 ∈ RingHom.ker SB.toB from hx)
          (show y.1.2 ∈ RingHom.ker SB.toB from hy)
        rw [← pow_two, IsSquareZeroExtension.ker_sq_eq_bot (f := SB.toB)] at h
        exact Ideal.mem_bot.mp h
    rw [← map_mul, hxy, map_zero]⟩
  Solution.of (RingHom.id A) (zeroKernelMap A B N) fromA' toB (by
      ext a
      exact DFunLike.congr_fun SB.comm_right a)
    { toFun := fun x ↦
        let r := Quotient.out x.1
        TrivSqZeroExt.snd r.1.1 + c (SB.kernelEquiv (ofMem (x := r.1.2) (by
          change SB.toB r.1.2 = 0
          exact (congrArg toB (Ideal.Quotient.mk_out x.1)).trans x.property)))
      invFun := fun n ↦
        ofMem (x := Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB n))
          (by change SB.toB 0 = 0; exact map_zero SB.toB)
      left_inv := by
        intro x
        apply Subtype.ext
        exact (pushoutInr_quotient_coordinate c SB _ _).trans (Ideal.Quotient.mk_out x.1)
      right_inv := by
        intro n
        apply pushoutInr_quotient_injective c SB
        exact (pushoutInr_quotient_coordinate c SB _ _).trans (Ideal.Quotient.mk_out _)
      map_add' := by
        intro x y
        let F (z : KernelModule toB) : N :=
          TrivSqZeroExt.snd (Quotient.out z.1).1.1 + c (SB.kernelEquiv (ofMem (x := (Quotient.out z.1).1.2)
            (show SB.toB (Quotient.out z.1).1.2 = 0 from
              (congrArg toB (Ideal.Quotient.mk_out z.1)).trans z.property)))
        have hF (z : KernelModule toB) :
            Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (F z)) = z.1 :=
          (pushoutInr_quotient_coordinate c SB _ _).trans (Ideal.Quotient.mk_out z.1)
        change F (x + y) = F x + F y
        apply pushoutInr_quotient_injective c SB
        change Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (F (x + y))) =
          Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (F x + F y))
        rw [hF]
        have hadd : pushoutInr c SB (F x + F y) = pushoutInr c SB (F x) + pushoutInr c SB (F y) := by
          apply Subtype.ext
          apply Prod.ext
          · change inr (F x + F y) = inr (F x) + inr (F y)
            exact inr_add B _ _
          · change (0 : SB.carrier) = 0 + 0
            simp
        rw [hadd, map_add, hF, hF]
        rfl
      map_smul' := by
        intro b x
        let F (z : KernelModule toB) : N :=
          TrivSqZeroExt.snd (Quotient.out z.1).1.1 + c (SB.kernelEquiv (ofMem (x := (Quotient.out z.1).1.2)
            (show SB.toB (Quotient.out z.1).1.2 = 0 from
              (congrArg toB (Ideal.Quotient.mk_out z.1)).trans z.property)))
        have hF (z : KernelModule toB) :
            Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (F z)) = z.1 :=
          (pushoutInr_quotient_coordinate c SB _ _).trans (Ideal.Quotient.mk_out z.1)
        change F (b • x) = b • F x
        apply pushoutInr_quotient_injective c SB
        change Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (F (b • x))) =
          Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (b • F x))
        rw [hF]
        obtain ⟨a, rfl⟩ := IsSquareZeroExtension.surjective (f := SB.toB) b
        let p : pushoutProduct (N := N) SB := ⟨(inl (SB.toB a), a), rfl⟩
        have hsmul := congrArg (fun z : RingHom.ker toB ↦ z.val)
          (smul_ker_image toB (Ideal.Quotient.mk (pushoutAntidiagonal c SB) p) x)
        simp only [Submodule.coe_smul, smul_eq_mul] at hsmul
        change (SB.toB a • x).1 = Ideal.Quotient.mk (pushoutAntidiagonal c SB) p * x.1 at hsmul
        rw [hsmul, ← hF x, ← map_mul]
        congr 1
        apply Subtype.ext
        apply Prod.ext
        · apply TrivSqZeroExt.ext
          · change SB.toB a * 0 = 0
            simp
          · change SB.toB a • F x + MulOpposite.op (0 : B) • (0 : N) = SB.toB a • F x
            simp
        · change a * 0 = 0
          exact mul_zero a }
    (by
      intro x
      have hx : x = 0 := by
        apply Subtype.ext
        exact x.property
      subst x
      simp only [map_zero, zeroKernelMap])

/-- The projection B'_1 → B is the quotient lift of B' → B on the fibre product. -/
theorem pushoutAlong_toB (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
    letI := SB.isSquareZero
    (pushoutAlong c SB).toB.comp (Ideal.Quotient.mk (pushoutAntidiagonal c SB)) =
      SB.toB.comp (RingHom.pullbackSnd (TrivSqZeroExt.fstHom B B N).toRingHom SB.toB) := rfl

/-- The inverse kernel identification sends n to the class of (inr n, 0). -/
theorem pushoutAlong_kernelEquiv_symm (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) (n : N) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
    letI := SB.isSquareZero
    -- Local instance justification (defeq pin): quotient maps use the carrier ring supplied by the pushout solution.
    letI := (pushoutAlong c SB).commRing
    -- Local instance justification (defeq pin): the kernel identification uses the pushout solution’s square-zero structure.
    letI := (pushoutAlong c SB).isSquareZero
    val ((pushoutAlong c SB).kernelEquiv.symm n) =
      Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB n) := rfl

/-- The identity-base connecting diagram from B' to the pushout along c. -/
def pushoutAlongDiagram (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    RelativeDiagram SB (pushoutAlong c SB) where
  t' := RingHom.id A
  t := RingHom.id A
  g := RingHom.id B
  ν := c.toAddMonoidHom
  map_smul_ν := c.map_smul
  comm_base := rfl
  comm_alg := by ext a; rfl
  comm_kernel := by intro x; exact map_zero c

/-- `pushoutAlongDiagram` has identity maps on A and B, and ν = c. -/
theorem pushoutAlongDiagram_spec (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    (pushoutAlongDiagram c SB).t' = RingHom.id A ∧
      (pushoutAlongDiagram c SB).t = RingHom.id A ∧
      (pushoutAlongDiagram c SB).g = RingHom.id B ∧
      (pushoutAlongDiagram c SB).ν = c.toAddMonoidHom := ⟨rfl, rfl, rfl, rfl⟩

/-- The canonical map from an extension to its coefficient pushout. -/
def toPushoutAlong (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    FittingMap (pushoutAlongDiagram c SB) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
  letI := SB.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SB.isSquareZero`.
  letI := SB.isSquareZero
  -- Local instance justification (defeq pin): quotient maps use the carrier ring supplied by the pushout solution.
  letI := (pushoutAlong c SB).commRing
  FittingMap.of (pushoutAlongDiagram c SB)
    ((Ideal.Quotient.mk (pushoutAntidiagonal c SB)).comp
      (RingHom.codRestrict
        (RingHom.prod ((inlHom B N).comp SB.toB) (RingHom.id SB.carrier))
        (pushoutProduct (N := N) SB) (fun b ↦ by
          change SB.toB b = SB.toB b
          rfl)))
    (by ext b; rfl)
    (by
      ext a
      apply congrArg (Ideal.Quotient.mk (pushoutAntidiagonal c SB))
      apply Subtype.ext
      apply Prod.ext
      · change inl (SB.toB (SB.fromA' a)) = inl (algebraMap A B a)
        exact congrArg inl (DFunLike.congr_fun SB.comm_right a)
      · rfl)
    (by
      letI := (pushoutAlong c SB).isSquareZero
      intro x
      apply (pushoutAlong c SB).kernelEquiv.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      change Ideal.Quotient.mk (pushoutAntidiagonal c SB)
          ⟨(inl (SB.toB (val x)), val x), _⟩ =
        Ideal.Quotient.mk (pushoutAntidiagonal c SB) (pushoutInr c SB (c (SB.kernelEquiv x)))
      have h := pushoutInr_quotient_coordinate c SB
        ⟨(inl (SB.toB (val x)), val x), rfl⟩ x.property
      have hx : ofMem (x := val x) x.property = x := by
        apply Subtype.ext
        rfl
      simpa only [snd_inl, zero_add, hx] using h.symm)

/-- `toPushoutAlong` is compatible with the projections to B and the maps from A. -/
theorem toPushoutAlong_spec (c : M →ₗ[B] N)
    (SB : Solution (B := B) (N := M) (RingHom.id A) (zeroKernelMap A B M)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SB.commRing`.
    letI := SB.commRing
    -- Local instance justification (defeq pin): quotient maps use the carrier ring supplied by the pushout solution.
    letI := (pushoutAlong c SB).commRing
    (pushoutAlong c SB).toB.comp (toPushoutAlong c SB).hom = SB.toB ∧
      (toPushoutAlong c SB).hom.comp SB.fromA' = (pushoutAlong c SB).fromA' := by
  exact ⟨(toPushoutAlong c SB).comm_toB, (toPushoutAlong c SB).comm_fromA'⟩

end SquareZeroExtension

end RingHom
