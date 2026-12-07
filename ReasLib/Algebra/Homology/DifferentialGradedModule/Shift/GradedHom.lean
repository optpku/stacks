module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded

/-!
# Homogeneous Maps and Source Shifts

This leaf complements the target-shift equivalence for closed homogeneous maps with the
source-shifted form.  It also provides the two canonical homogeneous identity maps relating a
differential graded module and one of its shifts.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedModule.Shift

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

private theorem hom_family_ext {M N : DifferentialGradedModule.{u, v} A}
    {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem cast_apply {M N N' : ModuleCat.{v} R} (h : N = N')
    (f : M →ₗ[R] N) (x : M) : ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

private theorem cast_apply₂ {P : ModuleCat.{w} R} {M : ModuleCat.{v} R}
    (N : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (f : M →ₗ[R] P →ₗ[R] N i) (x : M) (a : P) :
    ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (P →ₗ[R] N n)) h) f x a =
      cast (congrArg (fun n ↦ (N n : Type v)) h) (f x a) := by
  cases h
  rfl

private theorem cast_map {X Y : ℤ → Type v} (f : ∀ n, X n → Y n)
    {i j : ℤ} (h : i = j) {T : Type v} (hi : Y i = T) (hj : Y j = T)
    (x : X i) : cast hi (f i x) = cast hj (f j (cast (congrArg X h) x)) := by
  cases h
  cases hi
  rfl

private theorem cast_map' {X Y : ℤ → Type v} (f : ∀ n, X n → Y n)
    {i j : ℤ} (h : i = j) {S T : Type v}
    (hi : S = X i) (hj : S = X j) (oi : Y i = T) (oj : Y j = T) (x : S) :
    cast oi (f i (cast hi x)) = cast oj (f j (cast hj x)) := by
  cases h
  cases hi
  cases oi
  rfl

private theorem cast_smul (M : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (r : R) (x : M i) :
    cast (congrArg (fun i ↦ (M i : Type v)) h) (r • x) =
      r • cast (congrArg (fun i ↦ (M i : Type v)) h) x := by
  cases h
  rfl

private theorem cast_linearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) : ModuleCat.castLinearMap h (r • f) =
      r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

/-- Transporting an input degree commutes with the shifted differential. -/
private theorem shift_d_cast (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    {n p : ℤ} (h : n = p + k) (h' : n + 1 = (p + 1) + k) (x : M.X n) :
    (M[k]).d p (cast (congrArg (fun i ↦ (M.X i : Type v)) h) x) =
      (k.negOnePow : R) • cast (congrArg (fun i ↦ (M.X i : Type v)) h') (M.d n x) := by
  change ModuleCat.castLinearMap (congrArg M.X (shift_d_index p k))
    ((k.negOnePow : R) • M.d (p + k)) (cast _ x) = _
  rw [cast_linearMap_smul]
  simp only [LinearMap.smul_apply, cast_apply]
  exact congrArg (fun y ↦ (k.negOnePow : R) • y)
    (cast_map (fun p x ↦ M.d p x) h _ _ x).symm

/-- Transporting an input degree commutes with the shifted right action. -/
private theorem shift_smul_cast (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    {n p : ℤ} (m : ℤ) (h : n = p + k) (h' : n + m = (p + m) + k)
    (x : M.X n) (a : A.X m) :
    (M[k]).smul p m (cast (congrArg (fun i ↦ (M.X i : Type v)) h) x) a =
      cast (congrArg (fun i ↦ (M.X i : Type v)) h') (M.smul n m x a) := by
  change ModuleCat.castLinearMap
    (congrArg (fun i ↦ ModuleCat.of R (A.X m →ₗ[R] M.X i)) (shift_smul_index p m k))
    (M.smul (p + k) m) (cast _ x) a = _
  rw [cast_apply₂ M.X (shift_smul_index p m k)]
  exact (cast_map (fun p x ↦ M.smul p m x a) h _ _ x).symm

private theorem negOnePow_sq (k : ℤ) :
    (k.negOnePow : R) * (k.negOnePow : R) = 1 := by
  have hu : k.negOnePow * k.negOnePow = (1 : ℤˣ) := by
    rw [← Int.negOnePow_add, show k + k = 2 * k by omega, Int.negOnePow_two_mul]
  have hz : (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := congrArg Units.val hu
  simpa only [Int.cast_mul, Int.cast_one] using congrArg (fun z : ℤ ↦ (z : R)) hz

/-- Closedness is the signed commutation rule, expressed on homogeneous elements. -/
private theorem closed_iff {L M : DifferentialGradedModule.{u, v} A} {k : ℤ}
    (f : GradedHom A L M k) : gradedHomDifferential k f = 0 ↔
      ∀ n (x : L.X n),
        cast (congrArg (fun i ↦ (M.X i : Type v))
          (gradedHom_differential_left_index n k)) (M.d (n + k) (f.1 n x)) =
        (k.negOnePow : R) •
          cast (congrArg (fun i ↦ (M.X i : Type v))
            (gradedHom_differential_right_index n k)) (f.1 (n + 1) (L.d n x)) := by
  constructor
  · intro h n x
    have hx := congrArg (fun g : GradedHom A L M (k + 1) ↦ g.1 n x) h
    change (ModuleCat.castLinearMap (congrArg M.X (gradedHom_differential_left_index n k))
      ((M.d (n + k)).comp (f.1 n)) -
      (k.negOnePow : R) • ModuleCat.castLinearMap
        (congrArg M.X (gradedHom_differential_right_index n k))
        ((f.1 (n + 1)).comp (L.d n))) x = 0 at hx
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, cast_apply,
      LinearMap.comp_apply, sub_eq_zero] using hx
  · intro h
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    change (ModuleCat.castLinearMap (congrArg M.X (gradedHom_differential_left_index n k))
      ((M.d (n + k)).comp (f.1 n)) -
      (k.negOnePow : R) • ModuleCat.castLinearMap
        (congrArg M.X (gradedHom_differential_right_index n k))
        ((f.1 (n + 1)).comp (L.d n))) x = 0
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, cast_apply,
      LinearMap.comp_apply, sub_eq_zero] using h n x

/-- Reindexing a degree `-k` map after shifting its source by `k` gives degree zero. -/
theorem sourceTargetIndex (n k : ℤ) :
    (n + k) + (-k) = n := by omega

/-- Reindexing the source of a degree `-k` map recovers its original degree. -/
theorem sourceInputIndex (n k : ℤ) :
    (n - k) + k = n := by omega

/-- The target degree `n - k` is the homogeneous target degree `n + (-k)`. -/
theorem sourceOutputIndex (n k : ℤ) :
    n - k = n + (-k) := by omega

/-- Closed degree-`-k` homogeneous maps `M ⟶ N` are canonically DG-module maps
`M[k] ⟶ N`. -/
def sourceHomEquiv (M N : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    ClosedGradedHom A M N (-k) ≃ (M[k] ⟶ N) where
  toFun f :=
    { hom := fun n ↦ ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex n k)) (f.1 (n + k))
      comm_d := by
        intro n x
        change M.X (n + k) at x
        change ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex (n + 1) k))
          (f.1.1 ((n + 1) + k))
          (ModuleCat.castLinearMap (congrArg M.X (shift_d_index n k))
            ((k.negOnePow : R) • M.d (n + k)) x) =
          N.d n (ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex n k))
            (f.1.1 (n + k)) x)
        rw [cast_linearMap_smul]
        simp only [cast_apply, LinearMap.smul_apply, map_smul]
        rw [← cast_map (fun p x ↦ f.1.1 p x) (shift_d_index n k)
          (congrArg (fun i ↦ (N.X i : Type v))
            (show ((n + k) + 1) + -k = n + 1 by omega))
          (congrArg (fun i ↦ (N.X i : Type v)) (sourceTargetIndex (n + 1) k))
          (M.d (n + k) x)]
        have hn :
            cast (congrArg (fun i ↦ (N.X i : Type v))
              (show ((n + k) + -k) + 1 = n + 1 by omega))
              (N.d ((n + k) + -k) (f.1.1 (n + k) x)) =
            N.d n (cast (congrArg (fun i ↦ (N.X i : Type v))
              (sourceTargetIndex n k)) (f.1.1 (n + k) x)) :=
          cast_map (fun p x ↦ N.d p x) (sourceTargetIndex n k) _ rfl _
        rw [← hn]
        have hc := congrArg
          (cast (congrArg (fun i ↦ (N.X i : Type v))
            (show (n + k) + (-k + 1) = n + 1 by omega)))
          ((closed_iff f.1).1 f.2 (n + k) x)
        rw [cast_smul N.X (show (n + k) + (-k + 1) = n + 1 by omega)] at hc
        simpa only [cast_cast, Int.negOnePow_neg] using hc.symm
      comm_smul := by
        intro n m x a
        change M.X (n + k) at x
        change ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex (n + m) k))
          (f.1.1 ((n + m) + k))
          (ModuleCat.castLinearMap
            (congrArg (fun i ↦ ModuleCat.of R (A.X m →ₗ[R] M.X i)) (shift_smul_index n m k))
            (M.smul (n + k) m) x a) =
          N.smul n m (ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex n k))
            (f.1.1 (n + k)) x) a
        rw [cast_apply₂ M.X (shift_smul_index n m k)]
        simp only [cast_apply]
        rw [← cast_map (fun p x ↦ f.1.1 p x) (shift_smul_index n m k)
          (congrArg (fun i ↦ (N.X i : Type v))
            (show ((n + k) + m) + -k = n + m by omega))
          (congrArg (fun i ↦ (N.X i : Type v)) (sourceTargetIndex (n + m) k))
          (M.smul (n + k) m x a)]
        rw [f.1.property (n + k) m x a]
        simp only [cast_cast]
        exact cast_map (fun p x ↦ N.smul p m x a) (sourceTargetIndex n k) _ rfl
          (f.1.1 (n + k) x) }
  invFun g :=
    ⟨⟨fun n ↦ ModuleCat.castLinearMap (congrArg N.X (sourceOutputIndex n k))
          ((g.hom (n - k)).comp
            (ModuleCat.castLinearMap (congrArg M.X (sourceInputIndex n k).symm) LinearMap.id)),
        by
          intro n m x a
          simp only [cast_apply, LinearMap.comp_apply, LinearMap.id_apply]
          let y := cast (congrArg (fun i ↦ (M.X i : Type v))
            (sourceInputIndex n k).symm) x
          have hg := g.comm_smul (n - k) m y a
          rw [shift_smul_cast M k m (sourceInputIndex n k).symm
            (show n + m = ((n - k) + m) + k by omega) x a] at hg
          rw [← cast_map' (fun i x ↦ g.hom i x)
            (show (n - k) + m = (n + m) - k by omega)
            (congrArg (fun i ↦ (M.X i : Type v))
              (show n + m = ((n - k) + m) + k by omega))
            (congrArg (fun i ↦ (M.X i : Type v)) (sourceInputIndex (n + m) k).symm)
            (congrArg (fun i ↦ (N.X i : Type v))
              (show (n - k) + m = (n + m) + -k by omega))
            (congrArg (fun i ↦ (N.X i : Type v)) (sourceOutputIndex (n + m) k))
            (M.smul n m x a), hg]
          exact cast_map (fun p x ↦ N.smul p m x a) (sourceOutputIndex n k) _ _
            (g.hom (n - k) y)⟩,
      by
        apply (closed_iff _).2
        intro n x
        simp only [cast_apply, LinearMap.comp_apply, LinearMap.id_apply]
        let y := cast (congrArg (fun i ↦ (M.X i : Type v))
          (sourceInputIndex n k).symm) x
        have hg := g.comm_d (n - k) y
        rw [shift_d_cast M k (sourceInputIndex n k).symm
          (show n + 1 = ((n - k) + 1) + k by omega) x, map_smul] at hg
        rw [← cast_map (fun p x ↦ N.d p x) (sourceOutputIndex n k)
          (congrArg (fun i ↦ (N.X i : Type v))
            (show (n - k) + 1 = n + (-k + 1) by omega))
          (congrArg (fun i ↦ (N.X i : Type v)) (gradedHom_differential_left_index n (-k)))
          (g.hom (n - k) y), ← hg]
        rw [cast_smul N.X (show (n - k) + 1 = n + (-k + 1) by omega)]
        simp only [cast_cast, Int.negOnePow_neg]
        congr 1
        exact cast_map' (fun i x ↦ g.hom i x)
          (show (n - k) + 1 = (n + 1) - k by omega)
          (congrArg (fun i ↦ (M.X i : Type v))
            (show n + 1 = ((n - k) + 1) + k by omega))
          (congrArg (fun i ↦ (M.X i : Type v)) (sourceInputIndex (n + 1) k).symm)
          _ _ (M.d n x)⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _
      ((ModuleCat.castLinearMap _ (f.1.1 ((n - k) + k))).comp
        (ModuleCat.castLinearMap _ LinearMap.id)) x = f.1.1 n x
    simp only [cast_apply, LinearMap.comp_apply, LinearMap.id_apply, cast_cast]
    exact (cast_map (fun i x ↦ f.1.1 i x) (sourceInputIndex n k).symm rfl _ x).symm
  right_inv g := by
    apply hom_family_ext
    funext n
    apply LinearMap.ext
    intro x
    change ModuleCat.castLinearMap _
      ((g.hom ((n + k) - k)).comp
        (ModuleCat.castLinearMap _ LinearMap.id)) x = g.hom n x
    simp only [cast_apply, LinearMap.comp_apply, LinearMap.id_apply]
    exact (cast_map (fun i x ↦ g.hom i x) (show n = (n + k) - k by omega) rfl _ x).symm

/-- The source-shift equivalence evaluates a homogeneous map in degree `n + k` and reindexes
its target to degree `n`. -/
theorem sourceHomEquiv_hom (M N : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : ClosedGradedHom A M N (-k)) (n : ℤ) :
    (sourceHomEquiv M N k f).hom n =
      ModuleCat.castLinearMap (congrArg N.X (sourceTargetIndex n k)) (f.1 (n + k)) := rfl

/-- The target of the homogeneous identity `M ⟶ M[k]` is canonically the source degree. -/
theorem toGradedHomIndex (n k : ℤ) :
    n = (n + (-k)) + k := by omega

/-- The identity of `M`, regarded as a closed degree-`-k` homogeneous map `M ⟶ M[k]`. -/
def toGradedHom (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    ClosedGradedHom A M (M[k]) (-k) :=
  ⟨⟨fun n ↦ ModuleCat.castLinearMap (congrArg M.X (toGradedHomIndex n k)) LinearMap.id,
      by
        intro n m x a
        change ModuleCat.castLinearMap _ LinearMap.id (M.smul n m x a) =
          cast _ ((M[k]).smul (n + -k) m
            (ModuleCat.castLinearMap _ LinearMap.id x) a)
        simp only [cast_apply, LinearMap.id_apply]
        rw [shift_smul_cast M k m (toGradedHomIndex n k)
          (show n + m = (n + -k + m) + k by omega)]
        simp only [cast_cast]⟩,
    by
      apply (closed_iff _).2
      intro n x
      change cast _ ((M[k]).d (n + -k)
        (ModuleCat.castLinearMap _ LinearMap.id x)) =
        ((-k).negOnePow : R) •
          cast _ (ModuleCat.castLinearMap _ LinearMap.id (M.d n x))
      simp only [cast_apply, LinearMap.id_apply]
      rw [shift_d_cast M k (toGradedHomIndex n k)
        (show n + 1 = (n + -k + 1) + k by omega)]
      rw [cast_smul (M[k]).X (gradedHom_differential_left_index n (-k))]
      simp only [cast_cast, Int.negOnePow_neg]⟩

/-- The homogeneous identity `M ⟶ M[k]` is degreewise identity followed by reindexing. -/
theorem toGradedHom_apply (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (x : M.X n) :
    (toGradedHom M k).1 n x =
      cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) (toGradedHomIndex n k)) x := by
  change ModuleCat.castLinearMap (congrArg M.X (toGradedHomIndex n k)) LinearMap.id x = _
  rw [ModuleCat.castLinearMap_apply]
  rfl

/-- The identity of `M`, regarded as a closed degree-`k` homogeneous map `M[k] ⟶ M`. -/
def fromGradedHom (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    ClosedGradedHom A (M[k]) M k :=
  ⟨⟨fun _ ↦ LinearMap.id, by
      intro n m x a
      exact cast_apply₂ M.X (shift_smul_index n m k) (M.smul (n + k) m) x a⟩,
    by
      apply (closed_iff _).2
      intro n x
      change M.X (n + k) at x
      change cast (congrArg (fun i ↦ (M.X i : Type v))
        (gradedHom_differential_left_index n k)) (M.d (n + k) x) =
        (k.negOnePow : R) •
          cast (congrArg (fun i ↦ (M.X i : Type v))
            (gradedHom_differential_right_index n k))
            (ModuleCat.castLinearMap (congrArg M.X (shift_d_index n k))
              ((k.negOnePow : R) • M.d (n + k)) x)
      rw [cast_linearMap_smul]
      simp only [cast_apply, LinearMap.smul_apply]
      rw [cast_smul M.X (gradedHom_differential_right_index n k)]
      simp only [cast_cast, smul_smul, negOnePow_sq, one_smul]⟩

/-- The homogeneous identity `M[k] ⟶ M` acts as the identity in every degree. -/
theorem fromGradedHom_apply (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (x : (M[k]).X n) :
    (fromGradedHom M k).1 n x = x := rfl

end DifferentialGradedModule.Shift
