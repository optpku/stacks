module

public import Mathlib.RingTheory.DedekindDomain.Different
public import ReasLib.LinearAlgebra.Trace.Projective

@[expose] public section

universe u v w x

section Complementary

variable (A : Type u) (K : Type w) (B : Type v) (L : Type x)
variable [CommRing A] [CommRing K] [CommRing B] [CommRing L]
variable [algAK : Algebra A K] [algAB : Algebra A B]
variable [algBL : Algebra B L] [algKL : Algebra K L] [algAL : Algebra A L]
variable [towerAKL : IsScalarTower A K L] [towerABL : IsScalarTower A B L]

include algAB algAL towerAKL towerABL

/-- The complementary `B`-submodule in `L` defined by the trace pairing over `K`:
`x` belongs precisely when `Algebra.FiniteProjective.traceOrZero K L (b * x)` comes from `A` for every `b : B`. -/
noncomputable def Submodule.dedekindComplementary : Submodule B L where
  carrier := {x | ∀ b : B,
    Algebra.FiniteProjective.traceOrZero K L (algebraMap B L b * x) ∈ (algebraMap A K).range}
  zero_mem' := by
    intro b
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy b
    simpa only [mul_add, map_add] using
      (algebraMap A K).range.add_mem (hx b) (hy b)
  smul_mem' := by
    intro a x hx b
    simpa only [Algebra.smul_def, map_mul, mul_assoc] using hx (b * a)

/-- Membership in the complementary module is exactly the trace-integrality condition. -/
theorem Submodule.mem_dedekindComplementary_iff (x : L) :
    x ∈ Submodule.dedekindComplementary A K B L ↔
      ∀ b : B, Algebra.FiniteProjective.traceOrZero K L (algebraMap B L b * x) ∈
        (algebraMap A K).range := Iff.rfl

/-- The Dedekind different is the quotient of the canonical copy of `B` by its
complementary module, viewed as a `B`-submodule of `L`. -/
noncomputable def Submodule.dedekindDifferent : Submodule B L :=
  1 / Submodule.dedekindComplementary A K B L

/-- Membership in the Dedekind different means that multiplication carries the complementary
module into the canonical copy of `B`. -/
theorem Submodule.mem_dedekindDifferent_iff (x : L) :
    x ∈ Submodule.dedekindDifferent A K B L ↔
      ∀ y ∈ Submodule.dedekindComplementary A K B L,
        x * y ∈ (1 : Submodule B L) := sorry

end Complementary

section TraceDual

variable (A : Type u) (K : Type w) (B : Type v) (L : Type x)
variable [CommRing A] [Field K] [CommRing B] [Field L]
variable [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
variable [IsScalarTower A K L] [IsScalarTower A B L]

/-- The complementary module is the trace dual of the canonical copy of `B` in `L`. -/
theorem Submodule.dedekindComplementary_eq_traceDual :
    Submodule.dedekindComplementary A K B L =
      Submodule.traceDual A K (1 : Submodule B L) := sorry

end TraceDual
