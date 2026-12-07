module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Ideal.Quotient.Pow
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Flat module lifts versus bounded-above derived lifts

Over a nilpotent ring quotient, relative flat module liftability is equivalent to
bounded-above derived liftability after a flat algebra base change.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.ModuleCat.NilpotentLift

/-! The positive kernel-power quotients used in nilpotent induction. The ring
and algebra structures are the existing ideal-quotient structures, including
`Ideal.Quotient.powSuccAlgebra`; no intermediate ring or lift is selected. -/

namespace KernelPower

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The `n`th positive quotient by the kernel of the specified map. -/
abbrev stage (f : R →+* S) (n : ℕ) := R ⧸ (RingHom.ker f) ^ (n + 1)

/-- The canonical map from positive level `n + 1` to level `n`. -/
abbrev step (f : R →+* S) (n : ℕ) : stage f (n + 1) →+* stage f n :=
  Ideal.Quotient.factorPowSucc (RingHom.ker f) (n + 1)

@[simp] theorem step_mk (f : R →+* S) (n : ℕ) (r : R) :
    step f n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := rfl

/-- The kernel is the image of the preceding power, rather than a chosen ideal. -/
theorem step_kernel (f : R →+* S) (n : ℕ) :
    RingHom.ker (step f n) =
      ((RingHom.ker f) ^ (n + 1)).map (Ideal.Quotient.mk ((RingHom.ker f) ^ (n + 2))) :=
  Ideal.Quotient.factor_ker _

/-- Every positive transition is square-zero, including the transition to level zero. -/
theorem step_isSquareZero (f : R →+* S) (n : ℕ) :
    (step f n).IsSquareZeroExtension := by
  constructor
  · exact Ideal.Quotient.factor_surjective _
  · rw [step_kernel, ← Ideal.map_pow, ← pow_mul]
    apply Ideal.map_mk_eq_bot_of_le
    exact Ideal.pow_le_pow_right (by omega : n + 2 ≤ (n + 1) * 2)

/-- Reduction from any positive kernel-power quotient to the original target. -/
def reduction (f : R →+* S) (n : ℕ) : stage f n →+* S :=
  Ideal.Quotient.lift _ f (fun _ hr =>
    Ideal.pow_le_self (Nat.succ_ne_zero n) hr)

@[simp] theorem reduction_mk (f : R →+* S) (n : ℕ) (r : R) :
    reduction f n (Ideal.Quotient.mk _ r) = f r := rfl

/-- Reduction commutes with every successor transition. -/
theorem reduction_step (f : R →+* S) (n : ℕ) :
    (reduction f n).comp (step f n) = reduction f (n + 1) := by
  ext r
  rfl

/-- The bottom reduction is bijective when the original map is surjective. -/
theorem reduction_zero_bijective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Bijective (reduction f 0) := by
  constructor
  · intro x y h
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change f r = f s at h
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem r s).2
    change r - s ∈ (RingHom.ker f) ^ 1
    rw [Submodule.pow_one]
    change f (r - s) = 0
    simpa only [map_sub] using (sub_eq_zero.mpr h)
  · intro s
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩

/-- The specified bottom reduction as an algebra equivalence. Its inverse is
unique because `reduction_zero_bijective` is proved, not assumed or selected. -/
noncomputable def bottomEquiv [Algebra R S]
    (hf : Function.Surjective (algebraMap R S)) :
    stage (algebraMap R S) 0 ≃ₐ[R] S :=
  AlgEquiv.ofBijective
    { reduction (algebraMap R S) 0 with commutes' := fun _ => rfl }
    (reduction_zero_bijective _ hf)

@[simp] theorem bottomEquiv_mk [Algebra R S]
    (hf : Function.Surjective (algebraMap R S)) (r : R) :
    bottomEquiv hf (Ideal.Quotient.mk _ r) = algebraMap R S r := rfl

/-- A vanishing kernel power identifies its quotient with the original source.
Both maps are explicit quotient maps and the quotient-by-zero equivalence. -/
def topEquiv (f : R →+* S) (n : ℕ) (hn : (RingHom.ker f) ^ (n + 1) = ⊥) :
    stage f n ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R hn).trans (AlgEquiv.quotientBot R R)

@[simp] theorem topEquiv_mk (f : R →+* S) (n : ℕ)
    (hn : (RingHom.ker f) ^ (n + 1) = ⊥) (r : R) :
    topEquiv f n hn (Ideal.Quotient.mk _ r) = r := rfl

/-- Nilpotence supplies a finite endpoint. This is a proposition, not a choice of index. -/
theorem exists_top (f : R →+* S) (hf : IsNilpotent (RingHom.ker f)) :
    ∃ n : ℕ, (RingHom.ker f) ^ (n + 1) = ⊥ := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  rw [pow_succ, hn]
  simp

variable (P : Type u) [CommRing P] [Algebra R P]

/-- Base change of a kernel-power stage to a specified algebra. -/
abbrev algebraStage (f : R →+* S) (n : ℕ) := P ⊗[R] stage f n

/-- The actual tensor map between successive algebra stages. -/
def algebraStep (f : R →+* S) (n : ℕ) :
    algebraStage P f (n + 1) →ₐ[P] algebraStage P f n :=
  Algebra.TensorProduct.map (AlgHom.id P P)
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))

@[simp] theorem algebraStep_tmul (f : R →+* S) (n : ℕ) (p : P) (a : stage f (n + 1)) :
    algebraStep P f n (p ⊗ₜ[R] a) = p ⊗ₜ[R] step f n a := rfl

/-- The tensor presentation of the successor pushout. This comparison has an
explicit inverse, assembled from tensor symmetry and cancellation. -/
noncomputable def stepBaseChangeEquiv (f : R →+* S) (n : ℕ) :
    (algebraStage P f (n + 1) ⊗[stage f (n + 1)] stage f n) ≃+*
      algebraStage P f n :=
  (Algebra.TensorProduct.comm (stage f (n + 1)) _ _).toRingEquiv.trans
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : stage f n ≃ₐ[stage f (n + 1)] stage f n)
      (Algebra.TensorProduct.commRight R (stage f (n + 1)) P).symm).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange R (stage f (n + 1))
          (stage f n) (stage f n) P).toRingEquiv).trans
            (Algebra.TensorProduct.comm R (stage f n) P).toRingEquiv)

@[simp] theorem stepBaseChangeEquiv_tmul (f : R →+* S) (n : ℕ)
    (p : P) (a : stage f (n + 1)) (b : stage f n) :
    stepBaseChangeEquiv P f n ((p ⊗ₜ[R] a) ⊗ₜ[stage f (n + 1)] b) =
      p ⊗ₜ[R] (step f n a * b) := by
  simp [stepBaseChangeEquiv, Algebra.smul_def, mul_comm, step,
    Ideal.Quotient.powSuccAlgebra_algebraMap]

/-- The successor comparison preserves the map from the upper algebra stage. -/
theorem stepBaseChangeEquiv_left (f : R →+* S) (n : ℕ) :
    (stepBaseChangeEquiv P f n).toRingHom.comp
        (algebraMap (algebraStage P f (n + 1))
          (algebraStage P f (n + 1) ⊗[stage f (n + 1)] stage f n)) =
      (algebraStep P f n).toRingHom := by
  ext p <;>
    simp [Algebra.TensorProduct.algebraMap_apply, stepBaseChangeEquiv_tmul]

/-- The successor comparison preserves the map from the lower base stage. -/
theorem stepBaseChangeEquiv_right (f : R →+* S) (n : ℕ) :
    (stepBaseChangeEquiv P f n).toRingHom.comp
        (algebraMap (stage f n)
          (algebraStage P f (n + 1) ⊗[stage f (n + 1)] stage f n)) =
      algebraMap (stage f n) (algebraStage P f n) := by
  ext a
  simp [Algebra.TensorProduct.right_algebraMap_apply,
    Algebra.TensorProduct.one_def, stepBaseChangeEquiv_tmul]

/-- At a vanishing power, base change returns the given algebra, canonically. -/
noncomputable def algebraTopEquiv (f : R →+* S) (n : ℕ)
    (hn : (RingHom.ker f) ^ (n + 1) = ⊥) : algebraStage P f n ≃ₐ[P] P :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P)
    (topEquiv f n hn)).trans (Algebra.TensorProduct.rid R P P)

@[simp] theorem algebraTopEquiv_tmul (f : R →+* S) (n : ℕ)
    (hn : (RingHom.ker f) ^ (n + 1) = ⊥) (r : R) (q : P) :
    algebraTopEquiv P f n hn (q ⊗ₜ[R] Ideal.Quotient.mk _ r) =
      algebraMap R P r * q := by
  simp [algebraTopEquiv, Algebra.smul_def]

/-- The bottom algebra stage is the original tensor base change. -/
noncomputable def algebraBottomEquiv [Algebra R S]
    (hf : Function.Surjective (algebraMap R S)) :
    algebraStage P (algebraMap R S) 0 ≃ₐ[P] P ⊗[R] S :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) (bottomEquiv hf)

@[simp] theorem algebraBottomEquiv_tmul [Algebra R S]
    (hf : Function.Surjective (algebraMap R S)) (p : P) (r : R) :
    algebraBottomEquiv P hf (p ⊗ₜ[R] Ideal.Quotient.mk _ r) =
      p ⊗ₜ[R] algebraMap R S r := rfl

variable (Q : Type u) [CommRing Q] [Algebra P Q] [Algebra R Q]
  [IsScalarTower R P Q]

/-- The horizontal arrow at each stage is tensor base change of `P → Q`. -/
def horizontal (f : R →+* S) (n : ℕ) :
    algebraStage P f n →ₐ[P] algebraStage Q f n :=
  Algebra.TensorProduct.map (Algebra.ofId P Q) (AlgHom.id R (stage f n))

@[simp] theorem horizontal_tmul (f : R →+* S) (n : ℕ) (p : P) (a : stage f n) :
    horizontal P Q f n (p ⊗ₜ[R] a) = algebraMap P Q p ⊗ₜ[R] a := rfl

/-- The horizontal and vertical tensor maps commute at every stage. -/
theorem horizontal_step (f : R →+* S) (n : ℕ) :
    (horizontal P Q f n).toRingHom.comp (algebraStep P f n).toRingHom =
      (algebraStep Q f n).toRingHom.comp (horizontal P Q f (n + 1)).toRingHom := by
  ext p <;> rfl

/-- Each horizontal stage square is a pushout, with the algebra structure
induced by the specified horizontal map kept local. -/
theorem horizontal_isPushout (f : R →+* S) (n : ℕ) :
    letI := (horizontal P Q f n).toRingHom.toAlgebra
    letI : IsScalarTower P (algebraStage P f n) (algebraStage Q f n) :=
      IsScalarTower.of_algebraMap_eq (fun p => (horizontal P Q f n).commutes p |>.symm)
    Algebra.IsPushout P Q (algebraStage P f n) (algebraStage Q f n) := by
  letI := (horizontal P Q f n).toRingHom.toAlgebra
  letI : IsScalarTower P (algebraStage P f n) (algebraStage Q f n) :=
    IsScalarTower.of_algebraMap_eq (fun p => (horizontal P Q f n).commutes p |>.symm)
  exact Algebra.IsPushout.tensorProduct_tensorProduct R (stage f n) P Q (by
    rw [RingHom.algebraMap_toAlgebra]
    ext a
    simp [horizontal])

/-- The terminal horizontal map is the original `P → Q`. -/
theorem horizontal_top (f : R →+* S) (n : ℕ)
    (hn : (RingHom.ker f) ^ (n + 1) = ⊥) :
    (algebraTopEquiv Q f n hn).toRingHom.comp (horizontal P Q f n).toRingHom =
      (algebraMap P Q).comp (algebraTopEquiv P f n hn).toRingHom := by
  ext p <;>
    simp [algebraTopEquiv, Algebra.smul_def, IsScalarTower.algebraMap_apply R P Q]

/-- The bottom horizontal map is the original base-change map. -/
theorem horizontal_bottom [Algebra R S]
    (hf : Function.Surjective (algebraMap R S)) :
    (algebraBottomEquiv Q hf).toRingHom.comp (horizontal P Q (algebraMap R S) 0).toRingHom =
      (Algebra.TensorProduct.map (Algebra.ofId P Q) (AlgHom.id R S)).toRingHom.comp
        (algebraBottomEquiv P hf).toRingHom := by
  ext p <;> rfl

end KernelPower

/-- Existence of an `A'`-flat `P'`-module `M'` with
`(ModuleCat.extendScalars (algebraMap P' P)).obj M'` isomorphic to `M`. -/
def existsFlatLift (A' : Type u) [CommRing A'] (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P] [Algebra A' P']
    (M : ModuleCat.{u} P) : Prop :=
  ∃ M' : ModuleCat.{u} P',
    Module.Flat A' ((ModuleCat.restrictScalars (algebraMap A' P')).obj M') ∧
      IsIsomorphic ((ModuleCat.extendScalars (algebraMap P' P)).obj M') M

/-- Flat liftability is equivalent to the existence of a relatively flat module whose
extension of scalars is isomorphic to the given module. -/
theorem existsFlatLift_iff (A' : Type u) [CommRing A'] (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P] [Algebra A' P']
    (M : ModuleCat.{u} P) :
    existsFlatLift A' P' M ↔
      ∃ M' : ModuleCat.{u} P',
        Module.Flat A' ((ModuleCat.restrictScalars (algebraMap A' P')).obj M') ∧
          IsIsomorphic ((ModuleCat.extendScalars (algebraMap P' P)).obj M') M :=
  Iff.rfl

/-- Compose a relative flat lift with a specified intermediate reduction. The
lifting module and its flatness proof are retained; only the reduction isomorphism
is composed, using the canonical comparison for extension of scalars. -/
theorem existsFlatLift_of_intermediate {A' P' T P : Type u}
    [CommRing A'] [CommRing P'] [CommRing T] [CommRing P]
    [Algebra A' P'] [Algebra P' T] [Algebra T P] [Algebra P' P]
    [IsScalarTower P' T P]
    (N : ModuleCat.{u} T) (M : ModuleCat.{u} P)
    (hN : existsFlatLift A' P' N)
    (hNM : IsIsomorphic ((ModuleCat.extendScalars (algebraMap T P)).obj N) M) :
    existsFlatLift A' P' M := by
  obtain ⟨L, hL, ⟨i⟩⟩ := hN
  obtain ⟨j⟩ := hNM
  refine ⟨L, hL, ⟨?_⟩⟩
  exact eqToIso (congrArg (fun f => (ModuleCat.extendScalars f).obj L)
      (IsScalarTower.algebraMap_eq P' T P)) ≪≫
    (ModuleCat.extendScalarsComp (algebraMap P' T) (algebraMap T P)).app L ≪≫
      (ModuleCat.extendScalars (algebraMap T P)).mapIso i ≪≫ j

/-- Existence of a bounded-above complex of projective `P'`-modules whose termwise
extension of scalars to `P` represents the degree-zero derived object of `M`. -/
def existsBoundedAboveDerivedLift (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P]
    (M : ModuleCat.{u} P) : Prop :=
  ∃ complex : CochainComplex (ModuleCat.{u} P') ℤ, ∃ upperBound : ℤ,
    complex.IsStrictlyLE upperBound ∧
      (∀ degree : ℤ, Projective (complex.X degree)) ∧
        IsIsomorphic
          (DerivedCategory.Q.obj
            (((ModuleCat.extendScalars (algebraMap P' P)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj complex))
          (single0 M)

/-- Bounded-above derived liftability is equivalent to the existence of a strictly
bounded-above, termwise projective cochain complex whose scalar extension represents the
degree-zero derived module. -/
theorem existsBoundedAboveDerivedLift_iff (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P]
    (M : ModuleCat.{u} P) :
    existsBoundedAboveDerivedLift P' M ↔
      ∃ complex : CochainComplex (ModuleCat.{u} P') ℤ, ∃ upperBound : ℤ,
        complex.IsStrictlyLE upperBound ∧
          (∀ degree : ℤ, Projective (complex.X degree)) ∧
            IsIsomorphic
              (DerivedCategory.Q.obj
                (((ModuleCat.extendScalars (algebraMap P' P)).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj complex))
              (single0 M) :=
  Iff.rfl

/-- If `A' → A` is surjective with nilpotent kernel, `A' → P'` is flat, and `M` is an
`A`-flat module over `P' ⊗[A'] A`, then an `A'`-flat `P'`-module lift of `M` exists if and
only if a bounded-above derived extension lift of `single0 M` exists. -/
theorem existsFlatLift_iff_existsBoundedAboveDerivedLift
    {A' A P' : Type u} [CommRing A'] [CommRing A] [CommRing P']
    [Algebra A' A] [Algebra A' P'] [Module.Flat A' P']
    (hsurj : Function.Surjective (algebraMap A' A))
    (hker : IsNilpotent (RingHom.ker (algebraMap A' A)))
    (M : ModuleCat.{u} (P' ⊗[A'] A))
    (hMflat : Module.Flat A
      ((ModuleCat.restrictScalars (algebraMap A (P' ⊗[A'] A))).obj M)) :
    existsFlatLift A' P' M ↔ existsBoundedAboveDerivedLift P' M :=
  sorry


/-- Flat liftability depends only on the isomorphism class of the given module. -/
theorem existsFlatLift_iso_iff {A' P' P : Type u}
    [CommRing A'] [CommRing P'] [CommRing P] [Algebra A' P'] [Algebra P' P]
    {M N : ModuleCat.{u} P} (e : M ≅ N) :
    existsFlatLift A' P' M ↔ existsFlatLift A' P' N := by
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨i ≪≫ e⟩⟩
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨i ≪≫ e.symm⟩⟩

/-- Restriction along a ring equivalence preserves flat lifts when the specified
quotient maps from the lifting ring commute. The lifting module is unchanged. -/
theorem existsFlatLift_restrictScalars_iff_of_ringEquiv {A' P' P T : Type u}
    [CommRing A'] [CommRing P'] [CommRing P] [CommRing T]
    [Algebra A' P'] [Algebra P' P] [Algebra P' T]
    (e : P ≃+* T) (he : e.toRingHom.comp (algebraMap P' P) = algebraMap P' T)
    (M : ModuleCat.{u} T) :
    existsFlatLift A' P' ((ModuleCat.restrictScalars e.toRingHom).obj M) ↔
      existsFlatLift A' P' M := by
  let E := ModuleCat.extendScalars e.toRingHom
  let F := ModuleCat.restrictScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  let ε : F ⋙ E ≅ 𝟭 _ := asIso (ModuleCat.extendRestrictScalarsAdj e.toRingHom).counit
  have cmp (L : ModuleCat.{u} P') :
      E.obj ((ModuleCat.extendScalars (algebraMap P' P)).obj L) ≅
        (ModuleCat.extendScalars (algebraMap P' T)).obj L :=
    ((ModuleCat.extendScalarsComp (algebraMap P' P) e.toRingHom).app L).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj L) he)
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨(cmp L).symm ≪≫ E.mapIso i ≪≫ ε.app M⟩⟩
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨E.preimageIso (cmp L ≪≫ i ≪≫ (ε.app M).symm)⟩⟩

/-- Extension along a ring equivalence preserves and reflects relative flat lifts
for the same lifting ring and commuting quotient maps. -/
theorem existsFlatLift_extendScalars_iff_of_ringEquiv {A' P' P T : Type u}
    [CommRing A'] [CommRing P'] [CommRing P] [CommRing T]
    [Algebra A' P'] [Algebra P' P] [Algebra P' T]
    (e : P ≃+* T) (he : e.toRingHom.comp (algebraMap P' P) = algebraMap P' T)
    (M : ModuleCat.{u} P) :
    existsFlatLift A' P' M ↔
      existsFlatLift A' P' ((ModuleCat.extendScalars e.toRingHom).obj M) := by
  let E := ModuleCat.extendScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  have cmp (L : ModuleCat.{u} P') :
      E.obj ((ModuleCat.extendScalars (algebraMap P' P)).obj L) ≅
        (ModuleCat.extendScalars (algebraMap P' T)).obj L :=
    ((ModuleCat.extendScalarsComp (algebraMap P' P) e.toRingHom).app L).symm ≪≫
      eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj L) he)
  constructor
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨(cmp L).symm ≪≫ E.mapIso i⟩⟩
  · rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨L, hL, ⟨E.preimageIso (cmp L ≪≫ i)⟩⟩

/-- Base change of modules in a square whose vertical maps are specified equivalences. -/
noncomputable def extendScalars_restrictScalarsIsoOfRingEquiv {R S T U : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (f : R →+* S) (g : T →+* U) (e : R ≃+* T) (d : S ≃+* U)
    (h : d.toRingHom.comp f = g.comp e.toRingHom) (M : ModuleCat.{u} T) :
    (ModuleCat.extendScalars d.toRingHom).obj
      ((ModuleCat.extendScalars f).obj ((ModuleCat.restrictScalars e.toRingHom).obj M)) ≅
        (ModuleCat.extendScalars g).obj M := by
  let E : ModuleCat.{u} R ⥤ ModuleCat.{u} T := ModuleCat.extendScalars e.toRingHom
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  exact ((ModuleCat.extendScalarsComp f d.toRingHom).app _).symm ≪≫
    eqToIso (congrArg (fun k => (ModuleCat.extendScalars k).obj
      ((ModuleCat.restrictScalars e.toRingHom).obj M)) h) ≪≫
    (ModuleCat.extendScalarsComp e.toRingHom g).app _ ≪≫
    (ModuleCat.extendScalars g).mapIso
      ((asIso (ModuleCat.extendRestrictScalarsAdj e.toRingHom).counit).app M)

/-- Finite generation is preserved by restriction along a ring equivalence.
The comparison is the identity on the underlying additive group. -/
theorem finite_restrictScalars_of_ringEquiv {R T : Type u} [CommRing R] [CommRing T]
    (e : R ≃+* T) (M : ModuleCat.{u} T) [Module.Finite T M] :
    Module.Finite R ((ModuleCat.restrictScalars e.toRingHom).obj M) := by
  let l : M →ₛₗ[e.symm.toRingHom] ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro t m
        change t • m = e (e.symm t) • m
        rw [e.apply_symm_apply] }
  letI : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  exact Module.Finite.of_surjective l Function.surjective_id

end CategoryTheory.ModuleCat.NilpotentLift

end
