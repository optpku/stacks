module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Derivation.ToSquareZero
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.RingTheory.RingHom.SquareZero.Solution

/-!
# Connecting diagrams of relative square-zero solutions

A relative diagram packages two solutions of relative square-zero solutions together with connecting
maps on the present faces, omitting a filler of the unknown middle rings.
-/

@[expose] public section

noncomputable section

universe u

open KaehlerDifferential

namespace RingHom.SquareZeroExtension

variable {A₁' A₁ B₁ N₁ : Type u} {A₂' A₂ B₂ N₂ : Type u}
variable [CommRing A₁'] [CommRing A₁] [CommRing B₁] [Algebra A₁ B₁]
variable [CommRing A₂'] [CommRing A₂] [CommRing B₂] [Algebra A₂ B₂]
variable [AddCommGroup N₁] [Module B₁ N₁] [Module A₁ N₁] [IsScalarTower A₁ B₁ N₁]
variable [AddCommGroup N₂] [Module B₂ N₂] [Module A₂ N₂] [IsScalarTower A₂ B₂ N₂]

variable {π₁ : A₁' →+* A₁} [π₁.IsSquareZeroExtension]
variable {π₂ : A₂' →+* A₂} [π₂.IsSquareZeroExtension]
variable {c₁ : KernelModule π₁ →ₗ[A₁] N₁}
variable {c₂ : KernelModule π₂ →ₗ[A₂] N₂}

/-- A connecting diagram of two solutions of relative square-zero solutions, with the filler B'₁ → B'₂ omitted. -/
structure RelativeDiagram (S₁ : Solution (B := B₁) (N := N₁) π₁ c₁) (S₂ : Solution (B := B₂) (N := N₂) π₂ c₂) where
  /-- The map of square-zero source rings A'₁ →+* A'₂. -/
  t' : A₁' →+* A₂'
  /-- The map of base rings A₁ →+* A₂. -/
  t : A₁ →+* A₂
  /-- The map of algebras B₁ →+* B₂. -/
  g : B₁ →+* B₂
  /-- The additive map of kernels N₁ → N₂. -/
  ν : N₁ →+ N₂
  /-- ν is linear over B₁ after restriction along g. -/
  map_smul_ν : ∀ (b : B₁) (n : N₁), ν (b • n) = g b • ν n
  /-- The base square of square-zero extensions commutes. -/
  comm_base : π₂.comp t' = t.comp π₁
  /-- The algebra square commutes. -/
  comm_alg : g.comp (algebraMap A₁ B₁) = (algebraMap A₂ B₂).comp t
  /-- The left kernel square involving c₁, c₂, and ν commutes. -/
  comm_kernel : ∀ x : KernelModule π₁,
    ν (c₁ x) = c₂ (kerMapOfHoms t' t comm_base x)

namespace RelativeDiagram

/-- Assemble a relative diagram from connecting maps and the three face equalities. -/
def of (S₁ : Solution (B := B₁) (N := N₁) π₁ c₁) (S₂ : Solution (B := B₂) (N := N₂) π₂ c₂)
    (t' : A₁' →+* A₂') (t : A₁ →+* A₂) (g : B₁ →+* B₂) (ν : N₁ →+ N₂)
    (map_smul_ν : ∀ (b : B₁) (n : N₁), ν (b • n) = g b • ν n)
    (comm_base : π₂.comp t' = t.comp π₁)
    (comm_alg : g.comp (algebraMap A₁ B₁) = (algebraMap A₂ B₂).comp t)
    (comm_kernel : ∀ x : KernelModule π₁,
      ν (c₁ x) = c₂ (kerMapOfHoms t' t comm_base x)) :
    RelativeDiagram S₁ S₂ where
  t' := t'
  t := t
  g := g
  ν := ν
  map_smul_ν := map_smul_ν
  comm_base := comm_base
  comm_alg := comm_alg
  comm_kernel := comm_kernel

variable {S₁ : Solution (B := B₁) (N := N₁) π₁ c₁} {S₂ : Solution (B := B₂) (N := N₂) π₂ c₂}

/-- The present ring-homomorphism faces of a relative diagram commute. -/
theorem spec (D : RelativeDiagram S₁ S₂) :
    π₂.comp D.t' = D.t.comp π₁ ∧
      D.g.comp (algebraMap A₁ B₁) = (algebraMap A₂ B₂).comp D.t :=
  ⟨D.comm_base, D.comm_alg⟩

/-- The left kernel square of a relative diagram commutes. -/
theorem spec_kernel (D : RelativeDiagram S₁ S₂) (x : KernelModule π₁) :
    D.ν (c₁ x) = c₂ (kerMapOfHoms D.t' D.t D.comm_base x) := D.comm_kernel x

variable (D : RelativeDiagram S₁ S₂)

/-- N₂ as a B₁-module by restriction of scalars along the connecting map g. -/
@[reducible] def moduleRestrict : Module B₁ N₂ :=
  Module.compHom N₂ D.g

/-- N₂ as an A₁-module through B₁ → B₂. -/
@[reducible] def moduleRestrictA : Module A₁ N₂ :=
  Module.compHom N₂ (D.g.comp (algebraMap A₁ B₁))

/-- The restricted actions of A₁ and B₁ on N₂ form a scalar tower. -/
theorem isScalarTowerRestrict :
    -- Local instance justification (noncanonical choice): the B₁-action on N₂ is restriction along D.g.
    letI := moduleRestrict D
    -- Local instance justification (noncanonical choice): the A₁-action on N₂ is restriction along D.g.comp (algebraMap A₁ B₁).
    letI := moduleRestrictA D
    IsScalarTower A₁ B₁ N₂ := by
  letI := moduleRestrict D
  letI := moduleRestrictA D
  exact IsScalarTower.of_compHom A₁ B₁ N₂

/-- The B₁-linear map N₁ →ₗ[B₁] N₂ packaged from the additive connecting map ν. -/
def νLinear :
    -- Local instance justification (noncanonical choice): the B₁-action on N₂ is restriction along D.g.
    letI := moduleRestrict D
    N₁ →ₗ[B₁] N₂ :=
  -- Local instance justification (noncanonical choice): the B₁-action on N₂ is restriction along D.g.
  letI := moduleRestrict D
  { toFun := D.ν
    map_add' := D.ν.map_add
    map_smul' := D.map_smul_ν }

/-- `νLinear` recovers the additive connecting map ν. -/
theorem νLinear_apply (n : N₁) : νLinear D n = D.ν n := rfl

/-- The restricted differential Hom space attached to a relative diagram. -/
abbrev Differentials : Type u :=
  -- Local instance justification (noncanonical choice): the differential codomain is restricted along D.g.
  letI := moduleRestrict D
  Ω[B₁⁄A₁] →ₗ[B₁] N₂

end RelativeDiagram

variable {S₁ : Solution (B := B₁) (N := N₁) π₁ c₁} {S₂ : Solution (B := B₂) (N := N₂) π₂ c₂}

/-- A ring map B'₁ → B'₂ fitting into a relative diagram. -/
structure FittingMap (D : RelativeDiagram S₁ S₂) where
  /-- The filler homomorphism B'₁ →+* B'₂. -/
  hom :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    S₁.carrier →+* S₂.carrier
  /-- The filler is compatible with the projections to B₁ and B₂. -/
  comm_toB :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    S₂.toB.comp hom = D.g.comp S₁.toB
  /-- The filler is compatible with the structure maps from A'₁ and A'₂. -/
  comm_fromA' :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    hom.comp S₁.fromA' = S₂.fromA'.comp D.t'
  /-- The filler induces the given connecting map ν on kernels. -/
  induces :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₁.isSquareZero` is not globally registered on the structure Solution.
    letI := S₁.isSquareZero
    -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
    letI := S₂.isSquareZero
    ∀ x : KernelModule S₁.toB,
      S₂.kernelEquiv (kerMapOfHoms hom D.g comm_toB x) = D.ν (S₁.kernelEquiv x)

namespace FittingMap

/-- Assemble a fitting map from a ring homomorphism and the three compatibilities. -/
def of (D : RelativeDiagram S₁ S₂)
    (hom :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      S₁.carrier →+* S₂.carrier)
    (comm_toB :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      S₂.toB.comp hom = D.g.comp S₁.toB)
    (comm_fromA' :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      hom.comp S₁.fromA' = S₂.fromA'.comp D.t')
    (induces :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₁.isSquareZero` is not globally registered on the structure Solution.
      letI := S₁.isSquareZero
      -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
      letI := S₂.isSquareZero
      ∀ x : KernelModule S₁.toB,
        S₂.kernelEquiv (kerMapOfHoms hom D.g comm_toB x) = D.ν (S₁.kernelEquiv x)) :
    FittingMap D where
  hom := hom
  comm_toB := comm_toB
  comm_fromA' := comm_fromA'
  induces := induces

/-- A fitting map is compatible with the projections to Bᵢ, the maps from A'ᵢ, and ν. -/
theorem spec (D : RelativeDiagram S₁ S₂) (φ : FittingMap D) :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    S₂.toB.comp φ.hom = D.g.comp S₁.toB ∧
      φ.hom.comp S₁.fromA' = S₂.fromA'.comp D.t' := ⟨φ.comm_toB, φ.comm_fromA'⟩

/-- A fitting map induces the prescribed map on the square-zero kernels. -/
theorem spec_kernel (D : RelativeDiagram S₁ S₂) (φ : FittingMap D) :
    -- Local instance justification (proof-local temporary data): the kernel map has source carrier `S₁.carrier`.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): the kernel map has target carrier `S₂.carrier`.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): `KernelModule S₁.toB` uses the square-zero kernel structure stored in `S₁`.
    letI := S₁.isSquareZero
    -- Local instance justification (proof-local temporary data): `KernelModule S₂.toB` uses the square-zero kernel structure stored in `S₂`.
    letI := S₂.isSquareZero
    ∀ x : KernelModule S₁.toB,
      S₂.kernelEquiv (kerMapOfHoms φ.hom D.g φ.comm_toB x) = D.ν (S₁.kernelEquiv x) := by
  intro x
  exact φ.induces x

/-- The difference of two fitting maps, evaluated on B'₁, lands in the kernel of B'₂ → B₂. -/
theorem sub_mem_ker (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (x :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      S₁.carrier) :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    S₂.toB (φ'.hom x - φ.hom x) = 0 := by
  letI := S₁.commRing
  letI := S₂.commRing
  have h' : S₂.toB (φ'.hom x) = D.g (S₁.toB x) := by
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ'.comm_toB x
  have h : S₂.toB (φ.hom x) = D.g (S₁.toB x) := by
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ.comm_toB x
  rw [map_sub, h', h, sub_self]

private theorem inclusion_toB (D : RelativeDiagram S₁ S₂) (n : N₂) :
    -- Local instance justification (proof-local temporary data): the target carrier ring is
    -- unpacked from the stored solution while checking the kernel inclusion.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): the target square-zero law
    -- determines the kernel module used by `Solution.inclusion`.
    letI := S₂.isSquareZero
    S₂.toB (Solution.inclusion π₂ c₂ S₂ n) = 0 := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  change S₂.toB (val (S₂.kernelEquiv.symm n)) = 0
  exact (S₂.kernelEquiv.symm n).property

private theorem inclusion_mul_inclusion (D : RelativeDiagram S₁ S₂) (n m : N₂) :
    -- Local instance justification (proof-local temporary data): the target carrier ring is
    -- unpacked from the stored solution while multiplying two kernel elements.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): the target square-zero law
    -- gives the vanishing of products in the target kernel.
    letI := S₂.isSquareZero
    Solution.inclusion π₂ c₂ S₂ n * Solution.inclusion π₂ c₂ S₂ m = 0 := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  change val (S₂.kernelEquiv.symm n) * val (S₂.kernelEquiv.symm m) = 0
  have h := Ideal.mul_mem_mul (S₂.kernelEquiv.symm n).property (S₂.kernelEquiv.symm m).property
  rw [← pow_two, IsSquareZeroExtension.ker_sq_eq_bot (f := S₂.toB)] at h
  exact Ideal.mem_bot.mp h

private theorem inclusion_kernelEquiv (D : RelativeDiagram S₁ S₂)
    (k :
      letI := S₂.commRing
      letI := S₂.isSquareZero
      KernelModule S₂.toB) :
    -- Local instance justification (proof-local temporary data): unpack the target solution's
    -- ring and square-zero kernel while evaluating its inclusion.
    letI := S₂.commRing
    letI := S₂.isSquareZero
    Solution.inclusion π₂ c₂ S₂ (S₂.kernelEquiv k) = k.1 := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  change val (S₂.kernelEquiv.symm (S₂.kernelEquiv k)) = k.1
  rw [S₂.kernelEquiv.symm_apply_apply]
  rfl

private theorem inclusion_injective (D : RelativeDiagram S₁ S₂) :
    -- Local instance justification (proof-local temporary data): unpack the target solution's
    -- ring and square-zero kernel while proving injectivity of its kernel inclusion.
    letI := S₂.commRing
    letI := S₂.isSquareZero
    Function.Injective (Solution.inclusion π₂ c₂ S₂) := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  intro n m h
  have hk : S₂.kernelEquiv.symm n = S₂.kernelEquiv.symm m := by
    apply Subtype.ext
    change val (S₂.kernelEquiv.symm n) = val (S₂.kernelEquiv.symm m)
    exact h
  calc
    n = S₂.kernelEquiv (S₂.kernelEquiv.symm n) :=
      (S₂.kernelEquiv.apply_symm_apply n).symm
    _ = S₂.kernelEquiv (S₂.kernelEquiv.symm m) := congrArg S₂.kernelEquiv hk
    _ = m := S₂.kernelEquiv.apply_symm_apply m

private theorem kernelEquiv_mul_left (D : RelativeDiagram S₁ S₂)
    (a : letI := S₂.commRing; S₂.carrier)
    (k :
      letI := S₂.commRing
      letI := S₂.isSquareZero
      KernelModule S₂.toB) :
    -- Local instance justification (proof-local temporary data): the target carrier ring is
    -- unpacked from the stored solution while using its kernel module.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): the target square-zero law
    -- supplies the target-kernel module structure.
    letI := S₂.isSquareZero
    S₂.kernelEquiv (ofMem (x := a * (k.1 : S₂.carrier))
      ((RingHom.ker S₂.toB).mul_mem_left a k.property)) = S₂.toB a • S₂.kernelEquiv k := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  have hk :
      ofMem (x := a * (k.1 : S₂.carrier)) ((RingHom.ker S₂.toB).mul_mem_left a k.property) =
        S₂.toB a • k := by
    apply Subtype.ext
    exact congrArg (fun q : KernelModule S₂.toB => q.1)
      (smul_ker_image S₂.toB a k).symm
  rw [hk, S₂.kernelEquiv.map_smul]

private theorem mul_inclusion (D : RelativeDiagram S₁ S₂) (a : S₂.carrier) (n : N₂) :
    -- Local instance justification (proof-local temporary data): the target carrier ring is
    -- unpacked from the stored solution while multiplying by a kernel inclusion.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): the target square-zero law
    -- supplies the target-kernel module structure.
    letI := S₂.isSquareZero
    a * Solution.inclusion π₂ c₂ S₂ n =
      Solution.inclusion π₂ c₂ S₂ (S₂.toB a • n) := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  have hmem : a * (val (S₂.kernelEquiv.symm n)) ∈ RingHom.ker S₂.toB := by
    rw [RingHom.mem_ker, map_mul]
    have hn : S₂.toB (val (S₂.kernelEquiv.symm n)) = 0 :=
      (S₂.kernelEquiv.symm n).property
    rw [hn, mul_zero]
  have hk :
      ofMem (x := a * (val (S₂.kernelEquiv.symm n))) hmem =
        S₂.kernelEquiv.symm (S₂.toB a • n) := by
    apply Subtype.ext
    have hs := smul_ker_image S₂.toB a (S₂.kernelEquiv.symm n)
    calc
      a * val (S₂.kernelEquiv.symm n) =
          (a • S₂.kernelEquiv.symm n).1 := by rfl
      _ = (S₂.toB a • S₂.kernelEquiv.symm n).1 :=
        congrArg (fun q : KernelModule S₂.toB => q.1) hs.symm
      _ = (S₂.kernelEquiv.symm (S₂.toB a • n)).1 := by
        exact congrArg (fun q : KernelModule S₂.toB => q.1)
          (S₂.kernelEquiv.symm.map_smul (S₂.toB a) n).symm
  exact congrArg (fun z : KernelModule S₂.toB => z.1) hk

private theorem inclusion_mul (D : RelativeDiagram S₁ S₂) (n : N₂) (a : S₂.carrier) :
    -- Local instance justification (proof-local temporary data): the target carrier ring is
    -- unpacked from the stored solution while multiplying a kernel inclusion.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): the target square-zero law
    -- supplies the target-kernel module structure.
    letI := S₂.isSquareZero
    Solution.inclusion π₂ c₂ S₂ n * a =
      Solution.inclusion π₂ c₂ S₂ (S₂.toB a • n) := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  rw [mul_comm]
  exact mul_inclusion D a n

/-- The action of Hom_{B₁}(Ω[B₁⁄A₁], N₂) on fitting maps, sending φ to φ + D. -/
def perturb (D : RelativeDiagram S₁ S₂)
    (α : RelativeDiagram.Differentials D)
    (φ : FittingMap D) : FittingMap D :=
  -- Local instance justification (noncanonical choice): the B₁-action on N₂ is restriction along D.g.
  letI := RelativeDiagram.moduleRestrict D
  let f :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      S₁.carrier →+* S₂.carrier :=
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
      letI := S₂.commRing
      { toFun := fun x ↦
          -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
          letI := S₂.isSquareZero
          φ.hom x + Solution.inclusion π₂ c₂ S₂ (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x)))
        map_one' := by
          simp
        map_mul' := by
          letI := S₁.commRing
          letI := S₂.commRing
          letI := S₂.isSquareZero
          intro x y
          have hα :
              α (KaehlerDifferential.D A₁ B₁ (S₁.toB (x * y))) =
                D.g (S₁.toB x) •
                    α (KaehlerDifferential.D A₁ B₁ (S₁.toB y)) +
                  D.g (S₁.toB y) •
                    α (KaehlerDifferential.D A₁ B₁ (S₁.toB x)) := by
            rw [map_mul, Derivation.leibniz, map_add]
            simp only [LinearMap.map_smul]
            change D.g (S₁.toB x) •
                α (KaehlerDifferential.D A₁ B₁ (S₁.toB y)) +
              D.g (S₁.toB y) •
                α (KaehlerDifferential.D A₁ B₁ (S₁.toB x)) =
              D.g (S₁.toB x) •
                α (KaehlerDifferential.D A₁ B₁ (S₁.toB y)) +
              D.g (S₁.toB y) •
                α (KaehlerDifferential.D A₁ B₁ (S₁.toB x))
            rfl
          rw [map_mul, hα, map_add]
          simp only [add_mul, mul_add]
          have hyB : S₂.toB (φ.hom y) = D.g (S₁.toB y) := by
            simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ.comm_toB y
          have hxB : S₂.toB (φ.hom x) = D.g (S₁.toB x) := by
            simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ.comm_toB x
          rw [inclusion_mul D, mul_inclusion D, inclusion_mul_inclusion D, hyB, hxB]
          abel
        map_zero' := by
          simp
        map_add' := by
          letI := S₁.commRing
          letI := S₂.commRing
          letI := S₂.isSquareZero
          intro x y
          simp only [map_add, AddMonoidHom.map_add]
          abel }
  have hcomm_toB :
      letI := S₁.commRing
      letI := S₂.commRing
      S₂.toB.comp f = D.g.comp S₁.toB := by
    letI := S₁.commRing
    letI := S₂.commRing
    letI := S₂.isSquareZero
    ext x
    change S₂.toB (φ.hom x +
      Solution.inclusion π₂ c₂ S₂
        (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x)))) = D.g (S₁.toB x)
    rw [map_add, inclusion_toB D]
    simpa only [RingHom.comp_apply, add_zero] using DFunLike.congr_fun φ.comm_toB x
  have hcomm_fromA' :
      letI := S₁.commRing
      letI := S₂.commRing
      f.comp S₁.fromA' = S₂.fromA'.comp D.t' := by
    letI := S₁.commRing
    letI := S₂.commRing
    letI := S₂.isSquareZero
    ext x
    change f (S₁.fromA' x) = S₂.fromA' (D.t' x)
    change φ.hom (S₁.fromA' x) +
        Solution.inclusion π₂ c₂ S₂
          (α (KaehlerDifferential.D A₁ B₁
            (S₁.toB (S₁.fromA' x)))) =
      S₂.fromA' (D.t' x)
    have hx :
        KaehlerDifferential.D A₁ B₁ (S₁.toB (S₁.fromA' x)) = 0 := by
      have htoB : S₁.toB (S₁.fromA' x) = algebraMap A₁ B₁ (π₁ x) :=
        DFunLike.congr_fun S₁.comm_right x
      rw [htoB]
      simp [Derivation.map_algebraMap]
    rw [hx, map_zero, AddMonoidHom.map_zero]
    simpa only [RingHom.comp_apply, add_zero] using DFunLike.congr_fun φ.comm_fromA' x
  have hcomm : S₂.toB.comp f = D.g.comp S₁.toB := hcomm_toB
  { hom := f
    comm_toB := hcomm
    comm_fromA' := hcomm_fromA'
    induces := by
      letI := S₁.commRing
      letI := S₂.commRing
      letI := S₁.isSquareZero
      letI := S₂.isSquareZero
      intro x
      have hzero :
          Solution.inclusion π₂ c₂ S₂
            (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x.1))) = 0 := by
        have hx : S₁.toB x.1 = 0 := x.2
        rw [hx]
        simp
      have hf : f x.1 = φ.hom x.1 := by
        change φ.hom x.1 +
            Solution.inclusion π₂ c₂ S₂
              (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x.1))) = φ.hom x.1
        rw [hzero, add_zero]
      have hker : kerMapOfHoms f D.g hcomm x =
          kerMapOfHoms φ.hom D.g φ.comm_toB x := by
        apply Subtype.ext
        exact hf
      rw [hker]
      exact φ.induces x }

/-- `perturb` adds the derivation associated to α through the square-zero kernel of B'₂. -/
theorem perturb_hom (D : RelativeDiagram S₁ S₂)
    (α : RelativeDiagram.Differentials D)
    (φ : FittingMap D)
    (x :
      -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
      letI := S₁.commRing
      S₁.carrier) :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
    letI := S₂.isSquareZero
    (perturb D α φ).hom x =
      φ.hom x + Solution.inclusion π₂ c₂ S₂ (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x))) := by
  rfl

/-- The pointwise difference of fitting maps, transported from the actual kernel to N₂. -/
def differenceValue (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (y : S₁.carrier) : N₂ :=
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  S₂.kernelEquiv
    (ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom y - φ.hom y))
      (sub_mem_ker D φ φ' y)))

private theorem differenceValue_eq (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (y z : S₁.carrier) (h : S₁.toB y = S₁.toB z) :
    differenceValue D φ φ' y = differenceValue D φ φ' z := by
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  have hk : y - z ∈ RingHom.ker S₁.toB := by
    rw [RingHom.mem_ker]
    simp [map_sub, h]
  let k : KernelModule S₁.toB := ofMem hk
  have he :
      kerMapOfHoms φ'.hom D.g φ'.comm_toB k =
        kerMapOfHoms φ.hom D.g φ.comm_toB k := by
    apply S₂.kernelEquiv.injective
    exact (φ'.induces k).trans (φ.induces k).symm
  have he' : φ'.hom (y - z) = φ.hom (y - z) := by
    have hh := congrArg (fun q : KernelModule S₂.toB => q.1) he
    change φ'.hom (y - z) = φ.hom (y - z) at hh
    exact hh
  have he'' : φ'.hom y - φ'.hom z = φ.hom y - φ.hom z := by
    simpa only [map_sub] using he'
  have hkdiff :
      ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom y - φ.hom y))
        (sub_mem_ker D φ φ' y)) =
        ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom z - φ.hom z))
          (sub_mem_ker D φ φ' z)) := by
    apply Subtype.ext
    change φ'.hom y - φ.hom y = φ'.hom z - φ.hom z
    calc
      φ'.hom y - φ.hom y =
          (φ'.hom y - φ'.hom z) - (φ.hom y - φ.hom z) +
            (φ'.hom z - φ.hom z) := by abel
      _ = φ'.hom z - φ.hom z := by rw [he'']; abel
  exact congrArg S₂.kernelEquiv hkdiff

private theorem differenceValue_add (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D) :
    letI := S₁.commRing
    ∀ (y z : S₁.carrier),
      differenceValue D φ φ' (y + z) =
        differenceValue D φ φ' y + differenceValue D φ φ' z := by
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  intro y z
  let ky : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom y - φ.hom y))
      (sub_mem_ker D φ φ' y))
  let kz : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom z - φ.hom z))
      (sub_mem_ker D φ φ' z))
  let ksum : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB)
      (r := φ'.hom (y + z) - φ.hom (y + z))) (sub_mem_ker D φ φ' (y + z)))
  have hsum : ksum = ky + kz := by
    apply Subtype.ext
    change φ'.hom (y + z) - φ.hom (y + z) =
      (φ'.hom y - φ.hom y) + (φ'.hom z - φ.hom z)
    simp only [map_add]
    abel
  change S₂.kernelEquiv ksum = S₂.kernelEquiv ky + S₂.kernelEquiv kz
  rw [← S₂.kernelEquiv.map_add, hsum]

private theorem differenceValue_mul (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D) :
    letI := S₁.commRing
    ∀ (y z : S₁.carrier),
      differenceValue D φ φ' (y * z) =
        D.g (S₁.toB y) • differenceValue D φ φ' z +
          D.g (S₁.toB z) • differenceValue D φ φ' y := by
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  intro y z
  let ky : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom y - φ.hom y))
      (sub_mem_ker D φ φ' y))
  let kz : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom z - φ.hom z))
      (sub_mem_ker D φ φ' z))
  let kprod : KernelModule S₂.toB :=
    ofMem (Iff.mpr (mem_ker (f := S₂.toB)
      (r := φ'.hom (y * z) - φ.hom (y * z))) (sub_mem_ker D φ φ' (y * z)))
  have hprod : kprod =
      ofMem ((RingHom.ker S₂.toB).mul_mem_left (φ'.hom y) kz.property) +
        ofMem ((RingHom.ker S₂.toB).mul_mem_left (φ.hom z) ky.property) := by
    apply Subtype.ext
    change φ'.hom (y * z) - φ.hom (y * z) =
      φ'.hom y * (φ'.hom z - φ.hom z) +
        φ.hom z * (φ'.hom y - φ.hom y)
    simp only [map_mul]
    ring
  change S₂.kernelEquiv kprod =
    D.g (S₁.toB y) • S₂.kernelEquiv kz +
      D.g (S₁.toB z) • S₂.kernelEquiv ky
  have hyB : S₂.toB (φ'.hom y) = D.g (S₁.toB y) := by
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ'.comm_toB y
  have hzB : S₂.toB (φ.hom z) = D.g (S₁.toB z) := by
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun φ.comm_toB z
  rw [← hyB, ← hzB,
    ← kernelEquiv_mul_left D (φ'.hom y) kz,
    ← kernelEquiv_mul_left D (φ.hom z) ky,
    ← S₂.kernelEquiv.map_add, hprod]

/-- The Hom_{B₁}(Ω[B₁⁄A₁], N₂) measuring the difference of two fitting maps. -/
def diff (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D) :
    RelativeDiagram.Differentials D :=
  -- Local instance justification (noncanonical choice): the B₁-action on N₂ is restriction along D.g.
  letI := RelativeDiagram.moduleRestrict D
  -- Local instance justification (noncanonical choice): the A₁-action on N₂ is restriction along D.g.comp (algebraMap A₁ B₁).
  letI := RelativeDiagram.moduleRestrictA D
  -- Local instance justification (noncanonical choice): the A₁/B₁ actions on N₂ form a tower through D.g.
  letI := RelativeDiagram.isScalarTowerRestrict D
  (linearMapEquivDerivation A₁ B₁).symm
    { toFun := fun b ↦
        -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
        letI := S₁.commRing
        -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
        letI := S₂.commRing
        -- Local instance justification (proof-local temporary data): bundled `S₁.isSquareZero` is not globally registered on the structure Solution.
        letI := S₁.isSquareZero
        -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
        letI := S₂.isSquareZero
        let y := Function.surjInv S₁.isSquareZero.surjective b
        S₂.kernelEquiv
          (ofMem (Iff.mpr (mem_ker (f := S₂.toB) (r := φ'.hom y - φ.hom y))
            (sub_mem_ker D φ φ' y)))
      map_add' := by
        letI := S₁.commRing
        letI := S₂.commRing
        letI := S₁.isSquareZero
        letI := S₂.isSquareZero
        intro b₁ b₂
        let y := Function.surjInv S₁.isSquareZero.surjective b₁
        let z := Function.surjInv S₁.isSquareZero.surjective b₂
        let w := Function.surjInv S₁.isSquareZero.surjective (b₁ + b₂)
        have hy : S₁.toB y = b₁ := Function.rightInverse_surjInv _ _
        have hz : S₁.toB z = b₂ := Function.rightInverse_surjInv _ _
        have hw : S₁.toB w = b₁ + b₂ := Function.rightInverse_surjInv _ _
        have hwyz : S₁.toB w = S₁.toB (y + z) := by
          rw [hw, map_add, hy, hz]
        change differenceValue D φ φ' w =
          differenceValue D φ φ' y + differenceValue D φ φ' z
        rw [differenceValue_eq D φ φ' w (y + z) hwyz,
          differenceValue_add]
      map_smul' := by
        letI := S₁.commRing
        letI := S₂.commRing
        letI := S₁.isSquareZero
        letI := S₂.isSquareZero
        intro r b
        let a' := Function.surjInv (IsSquareZeroExtension.surjective (f := π₁)) r
        let y := Function.surjInv S₁.isSquareZero.surjective b
        let w := Function.surjInv S₁.isSquareZero.surjective
          (algebraMap A₁ B₁ r • b)
        have ha' : π₁ a' = r := Function.rightInverse_surjInv _ _
        have hy : S₁.toB y = b := Function.rightInverse_surjInv _ _
        have hw : S₁.toB w = algebraMap A₁ B₁ r • b :=
          Function.rightInverse_surjInv _ _
        have hfrom : S₁.toB (S₁.fromA' a') = algebraMap A₁ B₁ r := by
          simpa only [RingHom.comp_apply, ha'] using
            DFunLike.congr_fun S₁.comm_right a'
        have hwy : S₁.toB w = S₁.toB (S₁.fromA' a' * y) := by
          rw [hw, map_mul, hfrom, hy]
          simp [Algebra.smul_def]
        have hzero : differenceValue D φ φ' (S₁.fromA' a') = 0 := by
          have heq : φ'.hom (S₁.fromA' a') = φ.hom (S₁.fromA' a') := by
            simpa only [RingHom.comp_apply] using
              (DFunLike.congr_fun φ'.comm_fromA' a').trans
                (DFunLike.congr_fun φ.comm_fromA' a').symm
          unfold differenceValue
          rw [← S₂.kernelEquiv.map_zero]
          apply congrArg S₂.kernelEquiv
          apply Subtype.ext
          change φ'.hom (S₁.fromA' a') - φ.hom (S₁.fromA' a') = 0
          rw [heq, sub_self]
        have hresult : differenceValue D φ φ' w =
            D.g (S₁.toB (S₁.fromA' a')) • differenceValue D φ φ' y := by
          rw [differenceValue_eq D φ φ' w (S₁.fromA' a' * y) hwy,
            differenceValue_mul]
          simp [hzero]
        rw [Algebra.smul_def]
        change differenceValue D φ φ'
            (Function.surjInv S₁.isSquareZero.surjective
              ((algebraMap A₁ B₁ r) * b)) =
          D.g (algebraMap A₁ B₁ r) •
            differenceValue D φ φ'
              (Function.surjInv S₁.isSquareZero.surjective b)
        rw [hfrom] at hresult
        simpa [w, y] using hresult
      map_one_eq_zero' := by
        letI := S₁.commRing
        letI := S₂.commRing
        letI := S₁.isSquareZero
        letI := S₂.isSquareZero
        let y := Function.surjInv S₁.isSquareZero.surjective 1
        have hy : S₁.toB y = 1 := Function.rightInverse_surjInv _ _
        have h : S₁.toB y = S₁.toB 1 := by rw [hy, map_one]
        change differenceValue D φ φ' y = 0
        rw [differenceValue_eq D φ φ' y 1 h]
        unfold differenceValue
        rw [← S₂.kernelEquiv.map_zero]
        apply congrArg S₂.kernelEquiv
        apply Subtype.ext
        change φ'.hom 1 - φ.hom 1 = 0
        rw [map_one, map_one, sub_self]
      leibniz' := by
        letI := S₁.commRing
        letI := S₂.commRing
        letI := S₁.isSquareZero
        letI := S₂.isSquareZero
        intro b₁ b₂
        let y := Function.surjInv S₁.isSquareZero.surjective b₁
        let z := Function.surjInv S₁.isSquareZero.surjective b₂
        let w := Function.surjInv S₁.isSquareZero.surjective (b₁ * b₂)
        have hy : S₁.toB y = b₁ := Function.rightInverse_surjInv _ _
        have hz : S₁.toB z = b₂ := Function.rightInverse_surjInv _ _
        have hw : S₁.toB w = b₁ * b₂ := Function.rightInverse_surjInv _ _
        have hwyz : S₁.toB w = S₁.toB (y * z) := by
          rw [hw, map_mul, hy, hz]
        change differenceValue D φ φ' w =
          b₁ • differenceValue D φ φ' z + b₂ • differenceValue D φ φ' y
        rw [differenceValue_eq D φ φ' w (y * z) hwyz,
          differenceValue_mul, hy, hz]
        change D.g b₁ • differenceValue D φ φ' z +
            D.g b₂ • differenceValue D φ φ' y = _
        rfl
      }

/-- The differential of two fitting maps evaluates to their pointwise difference. -/
theorem diff_apply (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (x : S₁.carrier) :
    -- Local instance justification (proof-local temporary data): the pointwise difference uses the front carrier ring.
    letI := S₁.commRing
    -- Local instance justification (proof-local temporary data): the pointwise difference uses the back carrier ring.
    letI := S₂.commRing
    Solution.inclusion π₂ c₂ S₂ (diff D φ φ' (KaehlerDifferential.D A₁ B₁ (S₁.toB x))) =
      φ'.hom x - φ.hom x := by
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  letI := RelativeDiagram.moduleRestrict D
  letI := RelativeDiagram.moduleRestrictA D
  letI := RelativeDiagram.isScalarTowerRestrict D
  let y := Function.surjInv S₁.isSquareZero.surjective (S₁.toB x)
  have hy : S₁.toB y = S₁.toB x := Function.rightInverse_surjInv _ _
  have hdiff :
      diff D φ φ' (KaehlerDifferential.D A₁ B₁ (S₁.toB x)) =
        differenceValue D φ φ' y := by
    change Derivation.liftKaehlerDifferential
      (R := A₁) (S := B₁) _
        (KaehlerDifferential.D A₁ B₁ (S₁.toB x)) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [hdiff, differenceValue_eq D φ φ' y x hy]
  exact inclusion_kernelEquiv D _

private theorem ext_hom_pre (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (h : φ.hom = φ'.hom) : φ = φ' := by
  cases φ
  cases φ'
  cases h
  rfl

/-- `diff` is the unique Hom(Ω, N₂) comparing two fitting maps, as a B₁-linear map. -/
theorem diff_spec (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D) :
    perturb D (diff D φ φ') φ = φ' := by
  letI := S₁.commRing
  letI := S₂.commRing
  apply ext_hom_pre
  ext x
  rw [perturb_hom, diff_apply]
  ring

private theorem ext_hom (D : RelativeDiagram S₁ S₂) (φ φ' : FittingMap D)
    (h : φ.hom = φ'.hom) : φ = φ' := by
  cases φ
  cases φ'
  cases h
  rfl

/-- Perturbation by the zero differential leaves a fitting map unchanged. -/
theorem perturb_zero (D : RelativeDiagram S₁ S₂) (φ : FittingMap D) :
    perturb D 0 φ = φ := by
  apply ext_hom
  ext x
  rw [perturb_hom]
  simp

/-- Perturbation is additive in the differential. -/
theorem perturb_add (D : RelativeDiagram S₁ S₂)
    (α β : RelativeDiagram.Differentials D)
    (φ : FittingMap D) :
    perturb D (α + β) φ = perturb D α (perturb D β φ) := by
  letI := S₁.commRing
  letI := S₂.commRing
  apply ext_hom
  ext x
  rw [perturb_hom, perturb_hom, perturb_hom]
  simp only [LinearMap.add_apply, AddMonoidHom.map_add]
  simpa only [add_assoc] using
    (congrArg (fun z : S₂.carrier => φ.hom x + z)
      (add_comm
        (Solution.inclusion π₂ c₂ S₂ (α (KaehlerDifferential.D A₁ B₁ (S₁.toB x))))
        (Solution.inclusion π₂ c₂ S₂ (β (KaehlerDifferential.D A₁ B₁ (S₁.toB x))))))

end FittingMap

/-- Every pair of fillers differs by a unique linear perturbation. -/
theorem fittingMap_principalHomogeneous (D : RelativeDiagram S₁ S₂)
    (φ φ' : FittingMap D) :
    ∃! α : RelativeDiagram.Differentials D, FittingMap.perturb D α φ = φ' := by
  letI := RelativeDiagram.moduleRestrict D
  letI := RelativeDiagram.moduleRestrictA D
  letI := RelativeDiagram.isScalarTowerRestrict D
  letI := S₁.commRing
  letI := S₂.commRing
  letI := S₁.isSquareZero
  letI := S₂.isSquareZero
  refine ⟨FittingMap.diff D φ φ', FittingMap.diff_spec D φ φ', ?_⟩
  intro α hα
  apply Derivation.liftKaehlerDifferential_unique
  apply Derivation.ext
  intro b
  let y := Function.surjInv S₁.isSquareZero.surjective b
  have hy : S₁.toB y = b := Function.rightInverse_surjInv _ _
  have hpt :
      (FittingMap.perturb D α φ).hom y =
        (FittingMap.perturb D (FittingMap.diff D φ φ') φ).hom y := by
    rw [hα, FittingMap.diff_spec]
  rw [FittingMap.perturb_hom, FittingMap.perturb_hom] at hpt
  have hi :
      Solution.inclusion π₂ c₂ S₂ (α (KaehlerDifferential.D A₁ B₁ b)) =
        Solution.inclusion π₂ c₂ S₂
          ((FittingMap.diff D φ φ') (KaehlerDifferential.D A₁ B₁ b)) := by
    have hpt' := add_left_cancel hpt
    simpa [hy] using hpt'
  exact FittingMap.inclusion_injective D hi

end SquareZeroExtension

end RingHom
