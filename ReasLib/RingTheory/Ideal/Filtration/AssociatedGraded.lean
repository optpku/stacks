module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.Filtration
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated graded objects of ideal filtrations

This file attaches the successive quotients, their direct sum, and its canonical external grading
to an arbitrary ideal filtration. These constructions depend only on the filtration; applications
such as inverse-limit filtrations belong in separate files.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.Filtration

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable {I : Ideal R}

/-- The degree-`n` quotient `Fⁿ / Fⁿ⁺¹` of an ideal filtration. -/
@[stacks 0GYM "graded piece of an ideal filtration"]
abbrev gradedPiece (F : I.Filtration M) (n : ℕ) : Type v :=
  F.N n ⧸ (F.N (n + 1)).submoduleOf (F.N n)

/-- The direct sum of the successive quotients of an ideal filtration. -/
@[stacks 0GYM "associated graded object of an ideal filtration"]
abbrev associatedGraded (F : I.Filtration M) : Type v :=
  DirectSum ℕ F.gradedPiece

/-- Equal representatives in equal degrees give the same quotient class, heterogeneously. -/
theorem gradedPiece_mk_heq (F : I.Filtration M) {n m : ℕ} (h : n = m)
    {x : F.N n} {y : F.N m} (hxy : (x : M) = (y : M)) :
    HEq (Submodule.Quotient.mk x : F.gradedPiece n)
      (Submodule.Quotient.mk y : F.gradedPiece m) := by
  subst m
  have hx : x = y := Subtype.ext hxy
  cases hx
  rfl

/-- Every element of a filtration quotient is annihilated by `I`. -/
theorem gradedPiece_isTorsionBySet (F : I.Filtration M) (n : ℕ) :
    Module.IsTorsionBySet R (F.gradedPiece n) I := by
  apply (Module.isTorsionBySet_quotient_iff _ _).mpr
  intro x r hr
  exact F.smul_le n (Submodule.smul_mem_smul hr x.property)

/-- A filtration quotient has its canonical module structure over `R ⧸ I`. -/
@[stacks 0GYM "quotient-ring module on a filtration graded piece", implicit_reducible]
noncomputable instance gradedPieceModuleQuotient
    (F : I.Filtration M) (n : ℕ) :
    Module (R ⧸ I) (F.gradedPiece n) :=
  (F.gradedPiece_isTorsionBySet n).module

/-- The quotient-ring action on a filtration piece is compatible with the original action. -/
noncomputable instance gradedPieceIsScalarTowerQuotient
    (F : I.Filtration M) (n : ℕ) :
    IsScalarTower R (R ⧸ I) (F.gradedPiece n) :=
  Module.IsTorsionBySet.isScalarTower (F.gradedPiece_isTorsionBySet n)

/-- The degree-`n` homogeneous submodule of the associated graded object of a filtration. -/
@[stacks 0GYM "grading of the associated graded object of an ideal filtration"]
def grade (F : I.Filtration M) (n : ℕ) :
    Submodule (R ⧸ I) F.associatedGraded :=
  LinearMap.range (DirectSum.lof (R ⧸ I) ℕ F.gradedPiece n)

/-- The canonical inclusion of a graded piece lands in the corresponding homogeneous subgroup. -/
@[simp]
theorem of_mem_grade (F : I.Filtration M) (n : ℕ) (x : F.gradedPiece n) :
    DirectSum.of F.gradedPiece n x ∈ F.grade n := by
  exact ⟨x, rfl⟩

namespace AssociatedGraded

/-- A degree-`d` ideal-power representative sends filtration stage `n` into stage `d + n`. -/
theorem smul_mem
    (F : I.Filtration M) {d n : ℕ}
    (x : Ideal.AssociatedGraded.stage I R d) (y : F.N n) :
    (x : R) • (y : M) ∈ F.N (d + n) := by
  have hx : (x : R) ∈ I ^ d :=
    (Ideal.PowerSubmodule.stage_regular I d) ▸ x.property
  exact F.pow_smul_le d n (Submodule.smul_mem_smul hx y.property)

/-- Scalar multiplication by an ideal-power representative, restricted to filtration stages. -/
def smulStage
    (F : I.Filtration M) (d n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R d) :
    F.N n →ₗ[R] F.N (d + n) :=
  LinearMap.codRestrict (F.N (d + n))
    ((x : R) • (F.N n).subtype) (smul_mem F x)

/-- The stage action carries the next filtration stage into the next target stage. -/
theorem smulStage_denominator_le
    (F : I.Filtration M) (d n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R d) :
    (F.N (n + 1)).submoduleOf (F.N n) ≤
      Submodule.comap (smulStage F d n x)
        ((F.N (d + n + 1)).submoduleOf (F.N (d + n))) := by
  intro y hy
  change (x : R) • (y : M) ∈ F.N (d + n + 1)
  simpa only [Nat.add_assoc] using smul_mem F x (⟨y, hy⟩ : F.N (n + 1))

/-- A fixed ideal-power representative acts on the corresponding filtration quotient. -/
def pieceSMulFromStage
    (F : I.Filtration M) (d n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R d) :
    F.gradedPiece n →ₗ[R] F.gradedPiece (d + n) :=
  Submodule.mapQ
    ((F.N (n + 1)).submoduleOf (F.N n))
    ((F.N (d + n + 1)).submoduleOf (F.N (d + n)))
    (smulStage F d n x) (smulStage_denominator_le F d n x)

/-- The action on a filtration quotient is additive in the ideal-power representative. -/
theorem pieceSMulFromStage_add
    (F : I.Filtration M) (d n : ℕ)
    (x y : Ideal.AssociatedGraded.stage I R d) :
    pieceSMulFromStage F d n (x + y) =
      pieceSMulFromStage F d n x + pieceSMulFromStage F d n y := by
  apply Submodule.quot_hom_ext
  intro z
  change (Submodule.Quotient.mk (smulStage F d n (x + y) z) : F.gradedPiece (d + n)) =
    Submodule.Quotient.mk (smulStage F d n x z) +
      Submodule.Quotient.mk (smulStage F d n y z)
  rw [← Submodule.Quotient.mk_add ((F.N (d + n + 1)).submoduleOf (F.N (d + n)))]
  congr 1
  apply Subtype.ext
  exact add_smul (x : R) (y : R) (z : M)

/-- The action on a filtration quotient is linear in the ideal-power representative. -/
theorem pieceSMulFromStage_smul
    (F : I.Filtration M) (d n : ℕ) (r : R)
    (x : Ideal.AssociatedGraded.stage I R d) :
    pieceSMulFromStage F d n (r • x) =
      r • pieceSMulFromStage F d n x := by
  apply Submodule.quot_hom_ext
  intro z
  change (Submodule.Quotient.mk (smulStage F d n (r • x) z) : F.gradedPiece (d + n)) =
    r • Submodule.Quotient.mk (smulStage F d n x z)
  rw [← Submodule.Quotient.mk_smul ((F.N (d + n + 1)).submoduleOf (F.N (d + n)))]
  congr 1
  apply Subtype.ext
  exact (smul_smul r (x : R) (z : M)).symm

/-- The action on a filtration quotient, linear in the ideal-power representative. -/
def pieceSMulLinearFromStage
    (F : I.Filtration M) (d n : ℕ) :
    Ideal.AssociatedGraded.stage I R d →ₗ[R]
      F.gradedPiece n →ₗ[R] F.gradedPiece (d + n) where
  toFun := pieceSMulFromStage F d n
  map_add' := pieceSMulFromStage_add F d n
  map_smul' := pieceSMulFromStage_smul F d n

/-- Representatives in the next ideal-power stage act trivially on every filtration quotient. -/
theorem pieceSMulLinearFromStage_denominator_le
    (F : I.Filtration M) (d n : ℕ) :
    Ideal.AssociatedGraded.denominator I R d ≤
      LinearMap.ker (pieceSMulLinearFromStage F d n) := by
  intro x hx
  apply Submodule.quot_hom_ext
  intro y
  change Submodule.Quotient.mk (smulStage F d n x y) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (x : R) • (y : M) ∈ F.N (d + n + 1)
  simpa only [Nat.add_right_comm] using
    smul_mem F (⟨x, hx⟩ : Ideal.AssociatedGraded.stage I R (d + 1)) y

/-- Homogeneous scalar multiplication on the quotient pieces of an ideal filtration. -/
def pieceSMul
    (F : I.Filtration M) (d n : ℕ) :
    Ideal.AssociatedGraded.piece I R d →ₗ[R]
      F.gradedPiece n →ₗ[R] F.gradedPiece (d + n) :=
  Submodule.liftQ
    (Ideal.AssociatedGraded.denominator I R d)
    (pieceSMulLinearFromStage F d n)
    (pieceSMulLinearFromStage_denominator_le F d n)

/-- A homogeneous element of `gr_I(R)` acts on a filtration quotient through its canonical
successive-quotient presentation. -/
def gradeSMul
    (F : I.Filtration M) (d n : ℕ) :
    Ideal.AssociatedGraded.grade I d →ₗ[R]
      F.gradedPiece n →ₗ[R] F.gradedPiece (d + n) :=
  (pieceSMul F d n).comp
    (Ideal.AssociatedGraded.gradeEquivPiece I d).toLinearMap

/-- The homogeneous action is multiplication of representatives, followed by the quotient map. -/
@[simp]
theorem gradeSMul_stageClassLinear_mk
    (F : I.Filtration M) (d n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R d) (y : F.N n) :
    gradeSMul F d n (Ideal.AssociatedGraded.stageClassLinear I d x)
        (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨(x : R) • (y : M), smul_mem F x y⟩ := by
  change pieceSMul F d n
    (Ideal.AssociatedGraded.gradeEquivPiece I d
      (Ideal.AssociatedGraded.stageClassLinear I d x)) (Submodule.Quotient.mk y) = _
  rw [Ideal.AssociatedGraded.gradeEquivPiece_stageClassLinear]
  rfl

/-- The homogeneous grades of `gr_I(R)` act on the quotient pieces of an ideal filtration. -/
noncomputable instance pieceGSMul (F : I.Filtration M) :
    GradedMonoid.GSMul
      (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n)) F.gradedPiece where
  smul := fun x y ↦ gradeSMul F _ _ x y

/-- The degree-zero homogeneous unit acts trivially on filtration quotient pieces. -/
theorem piece_one_smul
    (F : I.Filtration M) (x : GradedMonoid F.gradedPiece) :
    (1 : GradedMonoid (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n))) • x = x := by
  rcases x with ⟨n, x⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hu : (1 : Ideal.AssociatedGraded.grade I 0) =
      Ideal.AssociatedGraded.stageClassLinear I 0
        ⟨1, Ideal.AssociatedGraded.mem_stage_zero I R 1⟩ := by
    apply Subtype.ext
    simp only [Ideal.AssociatedGraded.stageClassLinear_coe,
      Ideal.AssociatedGraded.stageClass_zero, map_one]
    rfl
  change (⟨0 + n, gradeSMul F 0 n (1 : Ideal.AssociatedGraded.grade I 0)
      (Submodule.Quotient.mk y)⟩ : GradedMonoid F.gradedPiece) =
    ⟨n, Submodule.Quotient.mk y⟩
  rw [hu, gradeSMul_stageClassLinear_mk]
  apply Sigma.ext (Nat.zero_add n)
  apply F.gradedPiece_mk_heq (Nat.zero_add n)
  exact one_smul R (y : M)

/-- Homogeneous multiplication is associative with its action on filtration quotient pieces. -/
theorem piece_mul_smul
    (F : I.Filtration M)
    (a b : GradedMonoid (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n)))
    (x : GradedMonoid F.gradedPiece) :
    (a * b) • x = a • b • x := by
  rcases a with ⟨d, a⟩
  rcases b with ⟨e, b⟩
  rcases x with ⟨n, x⟩
  obtain ⟨a, rfl⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective I d a
  obtain ⟨b, rfl⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective I e b
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hab : GradedMonoid.GMul.mul (A := fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n))
      (Ideal.AssociatedGraded.stageClassLinear I d a)
      (Ideal.AssociatedGraded.stageClassLinear I e b) =
      Ideal.AssociatedGraded.stageClassLinear I (d + e)
        ⟨(a : R) * (b : R), Ideal.AssociatedGraded.stage_mul_mem I a b⟩ := by
    apply Subtype.ext
    simpa only [SetLike.coe_gMul, Ideal.AssociatedGraded.stageClassLinear_coe] using
      (Ideal.AssociatedGraded.stageClass_mul I a b).symm
  change (⟨(d + e) + n, gradeSMul F (d + e) n
      (GradedMonoid.GMul.mul (A := fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n))
        (Ideal.AssociatedGraded.stageClassLinear I d a)
        (Ideal.AssociatedGraded.stageClassLinear I e b)) (Submodule.Quotient.mk y)⟩ :
      GradedMonoid F.gradedPiece) =
    ⟨d + (e + n), gradeSMul F d (e + n) (Ideal.AssociatedGraded.stageClassLinear I d a)
      (gradeSMul F e n (Ideal.AssociatedGraded.stageClassLinear I e b)
        (Submodule.Quotient.mk y))⟩
  rw [hab, gradeSMul_stageClassLinear_mk, gradeSMul_stageClassLinear_mk,
    gradeSMul_stageClassLinear_mk]
  apply Sigma.ext (Nat.add_assoc d e n)
  apply F.gradedPiece_mk_heq (Nat.add_assoc d e n)
  exact mul_smul (a : R) (b : R) (y : M)

/-- The homogeneous action on filtration quotient pieces is a graded multiplicative action. -/
noncomputable instance pieceGMulAction (F : I.Filtration M) :
    GradedMonoid.GMulAction
      (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n)) F.gradedPiece where
  one_smul := piece_one_smul F
  mul_smul := piece_mul_smul F

/-- Homogeneous scalar multiplication distributes over addition in a filtration quotient. -/
theorem piece_smul_add
    (F : I.Filtration M) {d n : ℕ}
    (a : Ideal.AssociatedGraded.grade I d) (x y : F.gradedPiece n) :
    gradeSMul F d n a (x + y) =
      gradeSMul F d n a x + gradeSMul F d n a y := by
  exact map_add (gradeSMul F d n a) x y

/-- A homogeneous scalar sends zero to zero in every filtration quotient. -/
theorem piece_smul_zero
    (F : I.Filtration M) {d n : ℕ}
    (a : Ideal.AssociatedGraded.grade I d) :
    gradeSMul F d n a (0 : F.gradedPiece n) = 0 := by
  exact map_zero (gradeSMul F d n a)

/-- The homogeneous action is distributive in its filtration-piece argument. -/
noncomputable instance pieceGdistribMulAction (F : I.Filtration M) :
    DirectSum.GdistribMulAction
      (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n)) F.gradedPiece where
  smul_add := piece_smul_add F
  smul_zero := piece_smul_zero F

/-- Addition of homogeneous scalars distributes over their action on filtration quotients. -/
theorem piece_add_smul
    (F : I.Filtration M) {d n : ℕ}
    (a b : Ideal.AssociatedGraded.grade I d) (x : F.gradedPiece n) :
    gradeSMul F d n (a + b) x =
      gradeSMul F d n a x + gradeSMul F d n b x := by
  exact LinearMap.congr_fun (map_add (gradeSMul F d n) a b) x

/-- The zero homogeneous scalar acts trivially on filtration quotients. -/
theorem piece_zero_smul
    (F : I.Filtration M) {d n : ℕ} (x : F.gradedPiece n) :
    gradeSMul F d n (0 : Ideal.AssociatedGraded.grade I d) x = 0 := by
  exact LinearMap.congr_fun (map_zero (gradeSMul F d n)) x

/-- The successive quotients of an ideal filtration form a graded module over the homogeneous
pieces of `gr_I(R)`. -/
@[stacks 0GYM "graded action on the associated graded object of an ideal filtration"]
noncomputable instance pieceGmodule (F : I.Filtration M) :
    DirectSum.Gmodule
      (fun n : ℕ ↦ ↥(Ideal.AssociatedGraded.grade I n)) F.gradedPiece where
  add_smul := piece_add_smul F
  zero_smul := piece_zero_smul F

end AssociatedGraded

/-- The associated graded object of an ideal filtration is canonically a module over
`gr_I(R)`. -/
@[stacks 0GYM "associated graded module of an ideal filtration", implicit_reducible]
noncomputable instance moduleAssociatedGraded (F : I.Filtration M) :
    Module (Ideal.AssociatedGraded.ring I) F.associatedGraded :=
  Module.compHom F.associatedGraded
    (DirectSum.decomposeRingEquiv (Ideal.AssociatedGraded.grade I)).toRingHom

/-- A homogeneous scalar acts on a direct-sum generator by the corresponding piece action. -/
theorem associatedGraded_smul_of (F : I.Filtration M) {d n : ℕ}
    (a : Ideal.AssociatedGraded.grade I d) (x : F.gradedPiece n) :
    (a : Ideal.AssociatedGraded.ring I) • DirectSum.of F.gradedPiece n x =
      DirectSum.of F.gradedPiece (d + n) (AssociatedGraded.gradeSMul F d n a x) := by
  change DirectSum.Gmodule.smulAddMonoidHom _ _
    (DirectSum.decompose (Ideal.AssociatedGraded.grade I) a)
    (DirectSum.of F.gradedPiece n x) = _
  rw [DirectSum.decompose_coe, DirectSum.Gmodule.smulAddMonoidHom_apply_of_of]
  rfl

/-- The quotient-ring and associated-graded-ring actions form the canonical scalar tower. -/
noncomputable instance associatedGradedIsScalarTower
    (F : I.Filtration M) :
    IsScalarTower (R ⧸ I) (Ideal.AssociatedGraded.ring I) F.associatedGraded := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  change algebraMap (R ⧸ I) (Ideal.AssociatedGraded.ring I)
    (algebraMap R (R ⧸ I) r) • x = Ideal.Quotient.mk I r • x
  rw [← IsScalarTower.algebraMap_apply R (R ⧸ I) (Ideal.AssociatedGraded.ring I),
    ← Ideal.Quotient.Scalar.smul_eq_mk_smul (I := I) r x]
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero]
  | add x y hx hy => simp only [smul_add, hx, hy]
  | of n x =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hr : algebraMap R (Ideal.AssociatedGraded.ring I) r =
        (Ideal.AssociatedGraded.stageClassLinear I 0
          ⟨r, Ideal.AssociatedGraded.mem_stage_zero I R r⟩ : Ideal.AssociatedGraded.ring I) := by
      simp only [Ideal.AssociatedGraded.stageClassLinear_coe,
        Ideal.AssociatedGraded.stageClass_zero]
    rw [hr, associatedGraded_smul_of, AssociatedGraded.gradeSMul_stageClassLinear_mk,
      ← DirectSum.of_smul R]
    change DirectSum.of F.gradedPiece (0 + n)
      (Submodule.Quotient.mk ⟨r • (y : M), _⟩) =
        DirectSum.of F.gradedPiece n (Submodule.Quotient.mk (r • y))
    have hp : (⟨0 + n, Submodule.Quotient.mk
        ⟨r • (y : M), AssociatedGraded.smul_mem F
          ⟨r, Ideal.AssociatedGraded.mem_stage_zero I R r⟩ y⟩⟩ :
        GradedMonoid F.gradedPiece) = ⟨n, Submodule.Quotient.mk (r • y)⟩ := by
      apply Sigma.ext (Nat.zero_add n)
      apply F.gradedPiece_mk_heq (Nat.zero_add n)
      rfl
    exact congrArg (fun z : GradedMonoid F.gradedPiece ↦ DirectSum.of F.gradedPiece z.1 z.2)
      hp

/-- The homogeneous submodules give the canonical direct-sum decomposition. -/
theorem grade_isInternal (F : I.Filtration M) :
    DirectSum.IsInternal F.grade := by
  let g : F.associatedGraded →ₗ[R ⧸ I] DirectSum ℕ (fun n ↦ F.grade n) :=
    DirectSum.toModule (R ⧸ I) ℕ _ fun n ↦
      (DirectSum.lof (R ⧸ I) ℕ (fun n ↦ F.grade n) n).comp
        (DirectSum.lof (R ⧸ I) ℕ F.gradedPiece n).rangeRestrict
  have hg : (DirectSum.coeLinearMap F.grade).comp g = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change (DirectSum.coeLinearMap F.grade) (g (DirectSum.lof (R ⧸ I) ℕ F.gradedPiece n x)) =
      DirectSum.lof (R ⧸ I) ℕ F.gradedPiece n x
    rw [DirectSum.toModule_lof]
    exact DirectSum.coeLinearMap_lof F.grade n _
  have gh : g.comp (DirectSum.coeLinearMap F.grade) = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := x.property
    have hx : x = (DirectSum.lof (R ⧸ I) ℕ F.gradedPiece n).rangeRestrict y :=
      Subtype.ext hy.symm
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    change g (x : F.associatedGraded) = DirectSum.lof (R ⧸ I) ℕ (fun n ↦ F.grade n) n x
    rw [hx]
    exact DirectSum.toModule_lof (R ⧸ I) n y
  change Function.Bijective (DirectSum.coeLinearMap F.grade)
  exact ⟨(show Function.LeftInverse g (DirectSum.coeLinearMap F.grade) from
      fun x ↦ LinearMap.congr_fun gh x).injective,
    (show Function.RightInverse g (DirectSum.coeLinearMap F.grade) from
      fun x ↦ LinearMap.congr_fun hg x).surjective⟩

/-- The associated graded object carries its canonical decomposition by filtration degree. -/
noncomputable instance gradeDecomposition (F : I.Filtration M) :
    DirectSum.Decomposition F.grade :=
  F.grade_isInternal.chooseDecomposition

/-- The internal grading of `gr_I(R)` acts homogeneously on the grading of an ideal filtration. -/
@[stacks 0GYM "internal grading of an associated graded filtration module"]
noncomputable instance gradedSMulGrade (F : I.Filtration M) :
    SetLike.GradedSMul (Ideal.AssociatedGraded.grade I) F.grade := by
  constructor
  intro d n a x ha hx
  obtain ⟨y, rfl⟩ := hx
  change DirectSum.Gmodule.smulAddMonoidHom _ _
    (DirectSum.decompose (Ideal.AssociatedGraded.grade I) a)
    (DirectSum.of F.gradedPiece n y) ∈ F.grade (d + n)
  rw [DirectSum.decompose_of_mem _ ha,
    DirectSum.Gmodule.smulAddMonoidHom_apply_of_of]
  exact F.of_mem_grade (d + n) _

end Ideal.Filtration
