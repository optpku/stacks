module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.RingTheory.RingHom.LiftingSquare
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Solutions of a relative square-zero algebra extension

Given a square-zero surjection π : A' →+* A, an A-algebra B, a B-module N whose
A-action is restriction of scalars along A →+* B, and an A-linear map c from
ker π to N, a solution is a square-zero surjection B' →+* B together with a
B-linear identification of its kernel with N that induces c.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom
namespace SquareZeroExtension

variable {A' A : Type u} [CommRing A'] [CommRing A]

/-- A square-zero kernel is annihilated by itself. -/
theorem isTorsionBySet_ker (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module.IsTorsionBySet A' (ker π) (ker π) := by
  intro x a
  apply Subtype.ext
  change a.val * x.val = 0
  have h := Ideal.mul_mem_mul a.property x.property
  rw [← pow_two, IsSquareZeroExtension.ker_sq_eq_bot (f := π)] at h
  exact Ideal.mem_bot.mp h

/-- The quotient-ring action on a square-zero kernel. -/
instance instModuleKerQuot (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module (A' ⧸ ker π) (ker π) :=
  (isTorsionBySet_ker π).module

/-- A quotient representative computes the source action independently of its choice. -/
theorem out_mul_kernel (π : A' →+* A) [hπ : π.IsSquareZeroExtension]
    (a : A') (x : ker π) :
    Quotient.out (Ideal.Quotient.mk (ker π) a) * x.val = a * x.val := by
  have hm : Quotient.out (Ideal.Quotient.mk (ker π) a) - a ∈ ker π :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (Ideal.Quotient.mk_out _)
  have hz := Ideal.mul_mem_mul hm x.property
  rw [← pow_two, hπ.ker_sq_eq_bot] at hz
  exact sub_eq_zero.mp (by simpa only [sub_mul] using (Ideal.mem_bot.mp hz))

/-- The target action on the actual kernel. Its explicit representative formula preserves
legacy computations; all module laws descend along the surjection. The theorem
`smul_ker_eq_quotient` identifies it with restriction of the quotient-ring action. -/
instance instModuleKer (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    Module A (ker π) := by
  letI : SMul A (ker π) := ⟨fun a x ↦
    ⟨Quotient.out ((π.quotientKerEquivOfSurjective hπ.surjective).symm a) * x.val,
      Ideal.mul_mem_left (ker π) _ x.property⟩⟩
  apply Function.Surjective.moduleLeft π hπ.surjective
  intro a x
  apply Subtype.ext
  change Quotient.out ((π.quotientKerEquivOfSurjective hπ.surjective).symm (π a)) *
    x.val = a * x.val
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact out_mul_kernel π a x

/-- The target action can be computed using any lift of a scalar. -/
theorem smul_ker_image (π : A' →+* A) [hπ : π.IsSquareZeroExtension]
    (a : A') (x : ker π) : π a • x = a • x := by
  apply Subtype.ext
  change Quotient.out ((π.quotientKerEquivOfSurjective hπ.surjective).symm (π a)) *
    x.val = a * x.val
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact out_mul_kernel π a x

/-- The explicit target action is the quotient action restricted along `A ≃ A' ⧸ ker π`. -/
theorem smul_ker_eq_quotient (π : A' →+* A) [hπ : π.IsSquareZeroExtension]
    (a : A) (x : ker π) :
    a • x = (π.quotientKerEquivOfSurjective hπ.surjective).symm a • x := by
  obtain ⟨a, rfl⟩ := hπ.surjective a
  rw [smul_ker_image, RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

/-- As a module structure, the representative presentation is exactly restriction
of scalars of the quotient module, not an additional choice of action. -/
theorem instModuleKer_eq_compHom (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    instModuleKer π = Module.compHom (ker π)
      (π.quotientKerEquivOfSurjective hπ.surjective).symm.toRingHom :=
  Module.ext' _ _ (smul_ker_eq_quotient π)

/-- The kernel of a square-zero extension, as a type synonym of `RingHom.ker`. -/
def KernelModule (π : A' →+* A) [π.IsSquareZeroExtension] : Type u :=
  ker π

/-- The kernel module of a square-zero extension is an abelian group. -/
instance instAddCommGroup_kernelModule (π : A' →+* A) [π.IsSquareZeroExtension] :
    AddCommGroup (KernelModule π) :=
  inferInstanceAs (AddCommGroup (ker π))

/-- The kernel of a square-zero extension is a module over the source ring. -/
instance instModule_source (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module A' (KernelModule π) :=
  inferInstanceAs (Module A' (ker π))

/-- The underlying element of the source ring. -/
def val {π : A' →+* A} [π.IsSquareZeroExtension] (x : KernelModule π) : A' :=
  x.1

/-- Package an element of the kernel as a kernel-module element. -/
def ofMem {π : A' →+* A} [π.IsSquareZeroExtension] {x : A'} (hx : x ∈ ker π) :
    KernelModule π :=
  ⟨x, hx⟩

/-- Canonical identification of the kernel module with the kernel ideal. -/
def equivKer (π : A' →+* A) [π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A'] ker π :=
  LinearEquiv.refl A' (KernelModule π)

/-- An element of the source ring lies in the kernel module iff it vanishes under π. -/
theorem mem_iff (π : A' →+* A) [π.IsSquareZeroExtension] {x : A'} :
    (∃ y : KernelModule π, val y = x) ↔ π x = 0 := sorry

/-- The cotangent of the kernel, as a module over the target via A' ⧸ ker π ≃+* A. -/
instance instModule_cotangent (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    Module A (Ideal.Cotangent (ker π)) :=
  Module.compHom _
    (π.quotientKerEquivOfSurjective hπ.surjective).symm.toRingHom

/-- The source-linear identification of a square-zero kernel with its cotangent module. -/
def toCotangentEquiv_source (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A'] Ideal.Cotangent (ker π) :=
  LinearEquiv.ofBijective (Ideal.toCotangent (ker π))
    ⟨fun x y hxy =>
      Subtype.ext
        (sub_eq_zero.mp
          (Iff.mp (Submodule.mem_bot A')
            (Eq.subst (motive := fun I => x.1 - y.1 ∈ I) hπ.ker_sq_eq_bot
              ((Ideal.toCotangent_eq (I := ker π) (x := x) (y := y)).mp hxy)))),
      Ideal.toCotangent_surjective (ker π)⟩

/-- The kernel of a square-zero extension is a module over the target ring. -/
instance instModule_kernelModule (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module A (KernelModule π) :=
  inferInstanceAs (Module A (ker π))

/-- The target-linear identification of a square-zero kernel with its cotangent module. -/
def toCotangentEquiv (π : A' →+* A) [π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A] Ideal.Cotangent (ker π) :=
  { (toCotangentEquiv_source π).toAddEquiv with
    map_smul' := by
      intro a x
      obtain ⟨a, rfl⟩ := IsSquareZeroExtension.surjective (f := π) a
      change Ideal.toCotangent (ker π) (π a • (x : ker π)) =
        (π.quotientKerEquivOfSurjective
          (IsSquareZeroExtension.surjective (f := π))).symm (π a) •
            Ideal.toCotangent (ker π) x
      calc
        _ = Ideal.toCotangent (ker π) (a • (x : ker π)) :=
          congrArg (Ideal.toCotangent (ker π)) (smul_ker_image π a x)
        _ = _ := by
          rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
          exact (Ideal.toCotangent (ker π)).map_smul a x }

/-- The cotangent comparison is the quotient projection on elements. -/
theorem toCotangentEquiv_apply (π : A' →+* A) [π.IsSquareZeroExtension]
    (x : KernelModule π) :
    toCotangentEquiv π x = Ideal.toCotangent (ker π) x := rfl

/-- Purely algebraic identity comparison between the named kernel type and the actual kernel. -/
def kernelModuleComparison (π : A' →+* A) [π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A] ker π :=
  LinearEquiv.refl A (ker π)

/-- The algebraic kernel comparison preserves the underlying element. -/
theorem kernelModuleComparison_apply (π : A' →+* A) [π.IsSquareZeroExtension]
    (x : KernelModule π) : kernelModuleComparison π x = x := rfl

variable {B : Type u} [CommRing B] [Algebra A B]

variable (π : A' →+* A) [π.IsSquareZeroExtension]

/-- The map on square-zero kernels induced by a commutative square of ring homomorphisms. -/
def kerMapOfHoms {R' R S' S : Type u} [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) :
    KernelModule πR →+ KernelModule πS where
  toFun x :=
    ofMem
      (Iff.mpr (mem_ker (f := πS) (r := f' x.1))
        ((DFunLike.congr_fun hcomm x.1).trans
          ((congrArg f x.2).trans (map_zero f))))
  map_zero' := by apply Subtype.ext; exact map_zero f'
  map_add' := by intro x y; apply Subtype.ext; exact map_add f' x.1 y.1

/-- `kerMapOfHoms` acts by the source map of the square. -/
theorem kerMapOfHoms_apply {R' R S' S : Type u}
    [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) (x : KernelModule πR) :
    val (kerMapOfHoms f' f hcomm x) = f' (val x) := rfl

/-- The semilinear kernel map associated to any commuting square of square-zero extensions. -/
def kernelLinearMap {R' R S' S : Type u}
    [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) :
    ker πR →ₛₗ[f] ker πS where
  toFun x := kerMapOfHoms f' f hcomm x
  map_add' x y := (kerMapOfHoms f' f hcomm).map_add x y
  map_smul' r x := by
    obtain ⟨r, rfl⟩ := IsSquareZeroExtension.surjective (f := πR) r
    rw [smul_ker_image]
    have hc : f (πR r) = πS (f' r) := (DFunLike.congr_fun hcomm r).symm
    rw [hc, smul_ker_image]
    apply Subtype.ext
    exact f'.map_mul r x.val

/-- The semilinear kernel map applies the source ring map to the underlying element. -/
theorem kernelLinearMap_apply {R' R S' S : Type u}
    [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) (x : ker πR) :
    (kernelLinearMap f' f hcomm x).val = f' x.val := rfl

/-- Compatibility alias for the externally reserved `SquareZero.Fiber` consumer.
New solution interfaces and migrated consumers use `algebraMap` directly. -/
@[deprecated "Use algebraMap A B." (since := "2026-10-22")]
abbrev structureMap : A →+* B := algebraMap A B

/-- The algebra-map specialization of the canonical square kernel map. -/
abbrev kerMapOf {Bprime : Type u} [CommRing Bprime] (fromA' : A' →+* Bprime)
    (toB : Bprime →+* B)
    (hcomm : toB.comp fromA' = (algebraMap A B).comp π)
    [toB.IsSquareZeroExtension] : KernelModule π →+ KernelModule toB :=
  kerMapOfHoms fromA' (algebraMap A B) hcomm

variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N]
variable (c : KernelModule π →ₗ[A] N)

/-- A solution of the relative square-zero extension problem: a square-zero
surjection B' →+* B whose kernel is identified with N and which induces c.
The A-action on N is restriction along A →+* B. -/
structure Solution [IsScalarTower A B N] where
  /-- The unknown middle ring B'. -/
  carrier : Type u
  /-- Commutative ring structure on the middle term. -/
  [commRing : CommRing carrier]
  /-- The structure map A' →+* B'. -/
  fromA' : A' →+* carrier
  /-- The square-zero surjection B' →+* B. -/
  toB : carrier →+* B
  /-- The right-hand square commutes. -/
  comm_right : toB.comp fromA' = (algebraMap A B).comp π
  /-- The projection B' →+* B is a square-zero extension. -/
  [isSquareZero : toB.IsSquareZeroExtension]
  /-- B-linear identification of ker(B' →+* B) with N. -/
  kernelEquiv : KernelModule toB ≃ₗ[B] N
  /-- The induced map on kernels equals c. -/
  induces : ∀ x : KernelModule π,
    kernelEquiv (kerMapOf π fromA' toB comm_right x) = c x

namespace Solution

/-- Assemble a solution from a middle ring, its structure maps, a kernel
identification, and the induced-map condition. -/
def of [IsScalarTower A B N] {Bprime : Type u} [CommRing Bprime]
    (fromA' : A' →+* Bprime) (toB : Bprime →+* B)
    [hsq : toB.IsSquareZeroExtension]
    (comm_right : toB.comp fromA' = (algebraMap A B).comp π)
    (kernelEquiv : KernelModule toB ≃ₗ[B] N)
    (induces : ∀ x : KernelModule π,
      kernelEquiv (kerMapOf π fromA' toB comm_right x) = c x) :
    Solution (B := B) (N := N) π c where
  carrier := Bprime
  commRing := inferInstance
  fromA' := fromA'
  toB := toB
  comm_right := comm_right
  isSquareZero := hsq
  kernelEquiv := kernelEquiv
  induces := induces

/-- The right-hand square of a solution commutes. -/
theorem spec [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    S.toB.comp S.fromA' = (algebraMap A B).comp π := S.comm_right

/-- The kernel map of a solution preserves addition. -/
private theorem kerMap_map_add [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c)
    (x y : KernelModule π) :
    -- Local instance justification (proof-local temporary data): unpack the stored ring of the explicit solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): unpack its stored square-zero projection.
    letI := S.isSquareZero
    -- Local instance justification (search instability): the intermediate ring B is not determined by the kernel type.
    letI : Module A (KernelModule S.toB) := Module.compHom _ (algebraMap A B)
    kerMapOf π S.fromA' S.toB S.comm_right (x + y) =
      kerMapOf π S.fromA' S.toB S.comm_right x + kerMapOf π S.fromA' S.toB S.comm_right y := by
  letI := S.commRing
  letI := S.isSquareZero
  exact (kerMapOf π S.fromA' S.toB S.comm_right).map_add x y

/-- The kernel map of a solution respects the base-ring scalar action. -/
private theorem kerMap_map_smul [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c)
    (r : A) (x : KernelModule π) :
    -- Local instance justification (proof-local temporary data): unpack the stored ring of the explicit solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): unpack its stored square-zero projection.
    letI := S.isSquareZero
    -- Local instance justification (search instability): the intermediate ring B is not determined by the kernel type.
    letI : Module A (KernelModule S.toB) := Module.compHom _ (algebraMap A B)
    kerMapOf π S.fromA' S.toB S.comm_right (r • x) =
      r • kerMapOf π S.fromA' S.toB S.comm_right x := by
  letI := S.commRing
  letI := S.isSquareZero
  exact (kernelLinearMap S.fromA' (algebraMap A B) S.comm_right).map_smul' r x

/-- The A-linear map on kernels induced by a solution. -/
def kerMap [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): bundled `S.isSquareZero` is not globally registered on the structure Solution.
    letI := S.isSquareZero
    -- Local instance justification (search instability): restrict-scalars along Algebra A B cannot infer the intermediate ring B from KernelModule S.toB.
    letI : Module A (KernelModule S.toB) :=
      Module.compHom _ (algebraMap A B)
    KernelModule π →ₗ[A] KernelModule S.toB :=
  -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
  letI := S.commRing
  -- Local instance justification (proof-local temporary data): bundled `S.isSquareZero` is not globally registered on the structure Solution.
  letI := S.isSquareZero
  -- Local instance justification (search instability): restrict-scalars along Algebra A B cannot infer the intermediate ring B from KernelModule S.toB.
  letI : Module A (KernelModule S.toB) :=
    Module.compHom _ (algebraMap A B)
  { toFun := fun x => kerMapOf π S.fromA' S.toB S.comm_right x
    map_add' := by exact kerMap_map_add π c S
    map_smul' := by exact kerMap_map_smul π c S }

/-- `kerMapOf` acts by the structure map A' →+* B'. -/
theorem kerMapOf_apply {Bprime : Type u} [CommRing Bprime] (fromA' : A' →+* Bprime)
    (toB : Bprime →+* B) (hcomm : toB.comp fromA' = (algebraMap A B).comp π)
    [toB.IsSquareZeroExtension] (x : KernelModule π) :
    val (kerMapOf π fromA' toB hcomm x) = fromA' (val x) := rfl

/-- The inclusion determined by the coefficient identification sends zero to zero. -/
private theorem inclusion_map_zero [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    -- Local instance justification (proof-local temporary data): unpack the stored ring of the explicit solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): unpack its stored square-zero projection.
    letI := S.isSquareZero
    val (S.kernelEquiv.symm 0) = 0 := sorry

/-- The inclusion determined by the coefficient identification preserves addition. -/
private theorem inclusion_map_add [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c)
    (x y : N) :
    -- Local instance justification (proof-local temporary data): unpack the stored ring of the explicit solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): unpack its stored square-zero projection.
    letI := S.isSquareZero
    val (S.kernelEquiv.symm (x + y)) = val (S.kernelEquiv.symm x) + val (S.kernelEquiv.symm y) := sorry

/-- The additive inclusion of N into the middle ring of a solution. -/
def inclusion [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): bundled `S.isSquareZero` is not globally registered on the structure Solution.
    letI := S.isSquareZero
    N →+ S.carrier :=
  -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
  letI := S.commRing
  -- Local instance justification (proof-local temporary data): bundled `S.isSquareZero` is not globally registered on the structure Solution.
  letI := S.isSquareZero
  { toFun := fun n => val (S.kernelEquiv.symm n)
    map_zero' := by exact inclusion_map_zero π c S
    map_add' := by exact inclusion_map_add π c S }

/-- The identification of kernels induces the given map c. -/
theorem induces_eq [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c)
    (x : KernelModule π) :
    -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
    letI := S.commRing
    -- Local instance justification (proof-local temporary data): bundled `S.isSquareZero` is not globally registered on the structure Solution.
    letI := S.isSquareZero
    S.kernelEquiv (kerMapOf π S.fromA' S.toB S.comm_right x) = c x := S.induces x

/-- The right-hand commutative square of a solution, as a lifting square. -/
def toLiftingSquare [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
    letI := S.commRing
    LiftingSquare π S.toB :=
  -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
  letI := S.commRing
  { upper := S.fromA'
    lower := (algebraMap A B)
    comm := S.comm_right }

/-- The bottom row 0 ⟶ ker π ⟶ A' ⟶ A is exact at A'. -/
theorem exact_bottom :
    Set.range (val : KernelModule π → A') = (ker π : Set A') := sorry

end Solution

end SquareZeroExtension
end RingHom

