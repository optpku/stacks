module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import ReasLib.RingTheory.RingHom.SquareZero.Presentation

/-!
# Pullback of a square-zero A-algebra extension along a base map

Given 0 → N → C' → C → 0 and A → B → C, the base pullback constructs
B'_2 = C' ×_C B as a square-zero A-algebra extension of B by N.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom.SquareZeroExtension

variable {A C N : Type u}
variable [CommRing A] [CommRing C] [Algebra A C]
variable [AddCommGroup N] [Module C N] [Module A N] [IsScalarTower A C N]

/-- Pullback of 0 → N → C' → C → 0 along B → C, as a square-zero A-algebra
extension of B by N. The middle ring is the fibre product C' ×_C B. -/
def pullbackAlong (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    Solution (B := B) (N := N) (RingHom.id A) (zeroKernelMap A B N) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
  letI := SC.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SC.isSquareZero`.
  letI := SC.isSquareZero
  let fromA' :=
    RingHom.codRestrict (RingHom.prod SC.fromA' (algebraMap A B))
      (SC.toB.pullback (algebraMap B C)) (by
        intro a
        change SC.toB (SC.fromA' a) = algebraMap B C (algebraMap A B a)
        simpa only [RingHom.comp_apply, RingHom.id_apply,
          IsScalarTower.algebraMap_apply A B C] using
          DFunLike.congr_fun SC.comm_right a)
  let toB := RingHom.pullbackSnd SC.toB (algebraMap B C)
  -- Local instance justification (defeq pin): the explicitly specified fibre-product projection carries the square-zero laws required by Solution.of.
  letI : toB.IsSquareZeroExtension :=
    ⟨RingHom.surjective_pullbackSnd_of_surjective _ _ SC.isSquareZero.surjective, by
      rw [pow_two]
      apply le_antisymm _ bot_le
      apply Ideal.mul_le.mpr
      intro x hx y hy
      have hx0 : x.1.2 = 0 := hx
      have hy0 : y.1.2 = 0 := hy
      have hx1 : x.1.1 ∈ RingHom.ker SC.toB := by
        change SC.toB x.1.1 = 0
        exact (show SC.toB x.1.1 = algebraMap B C x.1.2 from x.property).trans
          (by rw [hx0, map_zero])
      have hy1 : y.1.1 ∈ RingHom.ker SC.toB := by
        change SC.toB y.1.1 = 0
        exact (show SC.toB y.1.1 = algebraMap B C y.1.2 from y.property).trans
          (by rw [hy0, map_zero])
      have hxy := Ideal.mul_mem_mul hx1 hy1
      rw [← pow_two, SC.isSquareZero.ker_sq_eq_bot] at hxy
      apply Ideal.mem_bot.mpr
      apply Subtype.ext
      exact Prod.ext (Ideal.mem_bot.mp hxy) (by simp [hx0, hy0])⟩
  Solution.of (RingHom.id A) (zeroKernelMap A B N) fromA' toB (by ext a; rfl)
    { toFun := fun x ↦
        SC.kernelEquiv
          (ofMem (x := RingHom.pullbackFst SC.toB (algebraMap B C) x.1) (by
            change SC.toB x.1.1.1 = 0
            exact (show SC.toB x.1.1.1 = algebraMap B C x.1.1.2 from x.1.property).trans
              (by rw [show x.1.1.2 = 0 from x.property, map_zero])))
      invFun := fun n ↦
        ofMem
          (x :=
            ⟨(Solution.inclusion (RingHom.id A) (zeroKernelMap A C N) SC n, (0 : B)), by
              change SC.toB (val (SC.kernelEquiv.symm n)) = algebraMap B C 0
              exact (show SC.toB (val (SC.kernelEquiv.symm n)) = 0 from
                (SC.kernelEquiv.symm n).property).trans (map_zero _).symm⟩)
          (by rfl)
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change val (SC.kernelEquiv.symm (SC.kernelEquiv _)) = _
          rw [SC.kernelEquiv.symm_apply_apply]
          rfl
        · exact x.property.symm
      right_inv := by
        intro n
        exact SC.kernelEquiv.apply_symm_apply n
      map_add' := by
        intro x y
        rw [← SC.kernelEquiv.map_add]
        congr 1
      map_smul' := by
        intro b x
        have h := (kernelLinearMap (RingHom.pullbackFst SC.toB (algebraMap B C))
          (algebraMap B C) (RingHom.pullback_comm_sq _ _)).map_smul' b x
        exact (congrArg SC.kernelEquiv h).trans
          ((SC.kernelEquiv.map_smul _ _).trans (algebraMap_smul C b _)) }
    (by
      intro x
      have hx : x = 0 := Subtype.ext x.property
      subst x
      change SC.kernelEquiv _ = 0
      calc
        _ = SC.kernelEquiv 0 := congrArg SC.kernelEquiv
          (Subtype.ext (map_zero SC.fromA'))
        _ = 0 := SC.kernelEquiv.map_zero)

/-- The projection B'_2 → B is the second projection of the ring fibre product. -/
theorem pullbackAlong_toB (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
    letI := SC.commRing
    -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
    letI := (pullbackAlong B SC).commRing
    (pullbackAlong B SC).toB = RingHom.pullbackSnd SC.toB (algebraMap B C) := rfl

/-- The identity-base connecting diagram from the pullback along B → C to C'. -/
def pullbackAlongDiagram (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    RelativeDiagram (pullbackAlong B SC) SC where
  t' := RingHom.id A
  t := RingHom.id A
  g := algebraMap B C
  ν := AddMonoidHom.id N
  map_smul_ν := by
    intro b n
    exact (algebraMap_smul C b n).symm
  comm_base := rfl
  comm_alg := by
    ext a
    exact (IsScalarTower.algebraMap_apply A B C a).symm
  comm_kernel := by intro x; rfl

/-- `pullbackAlongDiagram` has identity maps on A, g = algebraMap B C, and ν = id. -/
theorem pullbackAlongDiagram_spec (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    (pullbackAlongDiagram B SC).t' = RingHom.id A ∧
      (pullbackAlongDiagram B SC).t = RingHom.id A ∧
      (pullbackAlongDiagram B SC).g = algebraMap B C ∧
      (pullbackAlongDiagram B SC).ν = AddMonoidHom.id N :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The canonical map from a base pullback to the original extension. -/
def fromPullbackAlong (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    FittingMap (pullbackAlongDiagram B SC) :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
  letI := SC.commRing
  -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
  letI := (pullbackAlong B SC).commRing
  FittingMap.of (pullbackAlongDiagram B SC)
    (RingHom.pullbackFst SC.toB (algebraMap B C))
    (RingHom.pullback_comm_sq _ _) (by ext a; rfl)
    (by intro x; rfl)

/-- The C' projection of B'_2 is the first projection of the ring fibre product. -/
theorem pullbackAlong_fst (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
    letI := SC.commRing
    -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
    letI := (pullbackAlong B SC).commRing
    (fromPullbackAlong B SC).hom = RingHom.pullbackFst SC.toB (algebraMap B C) := rfl

/-- `fromPullbackAlong` is compatible with B → C and induces the identity on N. -/
theorem fromPullbackAlong_spec (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
    letI := SC.commRing
    -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
    letI := (pullbackAlong B SC).commRing
    SC.toB.comp (fromPullbackAlong B SC).hom =
        (algebraMap B C).comp (pullbackAlong B SC).toB ∧
      (fromPullbackAlong B SC).hom.comp (pullbackAlong B SC).fromA' = SC.fromA' := by
  exact ⟨(fromPullbackAlong B SC).comm_toB,
    (fromPullbackAlong B SC).comm_fromA'⟩

/-- The polynomial lift α' = (β' ∘ φ, α) of a presentation of B through C' ×_C B. -/
def pullbackAlong_presentationLift (B : Type u) [CommRing B] [Algebra A B] [Algebra B C]
    [IsScalarTower A B C] [Module B N] [IsScalarTower B C N] [IsScalarTower A B N]
    {ι κ : Type u} (G : Algebra.Generators A B ι) (H : Algebra.Generators A C κ)
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
    letI := (pullbackAlong B SC).commRing
    -- Local instance justification (defeq pin): the polynomial lift uses the algebra structure induced by the pullback solution’s supplied structure map.
    letI : Algebra A (pullbackAlong B SC).carrier := (pullbackAlong B SC).fromA'.toAlgebra
    G.Ring →ₐ[A] (pullbackAlong B SC).carrier :=
  -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
  letI := SC.commRing
  -- Local instance justification (defeq pin): kernel modules must use the supplied `SC.isSquareZero`.
  letI := SC.isSquareZero
  -- Local instance justification (defeq pin): evaluation uses the algebra structure induced by the supplied SC.fromA'.
  letI : Algebra A SC.carrier := SC.fromA'.toAlgebra
  -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
  letI := (pullbackAlong B SC).commRing
  -- Local instance justification (defeq pin): the polynomial lift uses the algebra structure induced by the pullback solution’s supplied structure map.
  letI : Algebra A (pullbackAlong B SC).carrier := (pullbackAlong B SC).fromA'.toAlgebra
  let β' := presentationLift H SC
  let φ := Algebra.Generators.Hom.toAlgHom (Algebra.Generators.defaultHom G H)
  let α := MvPolynomial.aeval G.val
  { toFun := fun p ↦ ⟨(β' (φ p), α p), by
      change SC.toB (presentationLift H SC (φ p)) = algebraMap B C (α p)
      rw [show SC.toB (presentationLift H SC (φ p)) = algebraMap H.Ring C (φ p) from
        DFunLike.congr_fun (presentationLift_comp H SC) (φ p)]
      simpa only [Algebra.Generators.algebraMap_apply] using
        (Algebra.Generators.defaultHom G H).algebraMap_toAlgHom p⟩
    map_one' := by
      apply Subtype.ext
      change (β' (φ 1), α 1) = (1, 1)
      exact Prod.ext (by simp) (by simp)
    map_mul' := by
      intro p q
      apply Subtype.ext
      change (β' (φ (p * q)), α (p * q)) =
        (β' (φ p) * β' (φ q), α p * α q)
      exact Prod.ext (by simp) (by simp)
    map_zero' := by
      apply Subtype.ext
      change (β' (φ 0), α 0) = (0, 0)
      exact Prod.ext (by simp) (by simp)
    map_add' := by
      intro p q
      apply Subtype.ext
      change (β' (φ (p + q)), α (p + q)) =
        (β' (φ p) + β' (φ q), α p + α q)
      exact Prod.ext (by simp) (by simp)
    commutes' := by
      intro a
      apply Subtype.ext
      change (β' (φ (algebraMap A G.Ring a)), α (algebraMap A G.Ring a)) =
        (SC.fromA' a, algebraMap A B a)
      exact Prod.ext (by simp [RingHom.algebraMap_toAlgebra]) (by simp) }

/-- `pullbackAlong_presentationLift` recovers α after composing with B'_2 → B. -/
theorem pullbackAlong_presentationLift_comp (B : Type u) [CommRing B] [Algebra A B]
    [Algebra B C] [IsScalarTower A B C] [Module B N] [IsScalarTower B C N]
    [IsScalarTower A B N] {ι κ : Type u}
    (G : Algebra.Generators A B ι) (H : Algebra.Generators A C κ)
    (SC : Solution (B := C) (N := N) (RingHom.id A) (zeroKernelMap A C N)) :
    -- Local instance justification (defeq pin): the dependent carrier ring must use the supplied `SC.commRing`.
    letI := SC.commRing
    -- Local instance justification (defeq pin): kernel modules must use the supplied `SC.isSquareZero`.
    letI := SC.isSquareZero
    -- Local instance justification (defeq pin): evaluation uses the algebra structure induced by the supplied SC.fromA'.
    letI : Algebra A SC.carrier := SC.fromA'.toAlgebra
    -- Local instance justification (defeq pin): fibre-product maps use the carrier ring supplied by the pullback solution.
    letI := (pullbackAlong B SC).commRing
    -- Local instance justification (defeq pin): the kernel identification uses the pullback solution’s square-zero structure.
    letI := (pullbackAlong B SC).isSquareZero
    -- Local instance justification (defeq pin): the polynomial lift uses the algebra structure induced by the pullback solution’s supplied structure map.
    letI : Algebra A (pullbackAlong B SC).carrier := (pullbackAlong B SC).fromA'.toAlgebra
    (pullbackAlong B SC).toB.comp (pullbackAlong_presentationLift B G H SC).toRingHom =
      algebraMap G.Ring B := by
  apply RingHom.ext
  intro p
  exact (G.algebraMap_apply p).symm

end SquareZeroExtension

end RingHom
