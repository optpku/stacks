module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Combinatorics.Enumerative.Composition
public import ReasLib.NumberTheory.FunctionField.MatrixAdele
public import ReasLib.NumberTheory.Automorphic.CuspForm

/-!
# Finite-level adelic cusp forms for general linear groups
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Matrix
open Finset TopologicalSpace
open scoped RestrictedProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom] [Projective X.hom] [GeometricallyIrreducible X.hom]

/-- Right invariance under `GL (Fin n) K`, via `GeneralLinearGroup.map` along
the diagonal embedding `K → A`. -/
def IsRightInvariantGL (n : ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) : Prop :=
  ∀ x γ, f (x * GeneralLinearGroup.map (adeleRing.algebraMap X) γ) = f x

/-- Unfold right `K`-invariance of a `GL (Fin n)`-adelic function. -/
theorem isRightInvariantGL_iff (n : ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) :
    IsRightInvariantGL X n f ↔
      ∀ x γ, f (x * GeneralLinearGroup.map (adeleRing.algebraMap X) γ) = f x :=
  Iff.rfl

/-- Left invariance under integral adelic matrices equal to the identity
outside the open. -/
def IsLeftInvariantOn (n : ℕ) (U : X.left.Opens) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) : Prop :=
  ∀ (u : GL (Fin n) (integerAdeleRing X)),
    (∀ w : closedPoints X.left, w.1 ∉ U → ∀ i j : Fin n,
      u.val i j w = if i = j then 1 else 0) →
    ∀ x, f (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) = f x

/-- Open invariance is simultaneous invariance under the integral adelic
subgroup supported on the open. -/
theorem isLeftInvariantOn_iff (n : ℕ) (U : X.left.Opens) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) :
    IsLeftInvariantOn X n U f ↔
      ∀ (u : GL (Fin n) (integerAdeleRing X)),
        (∀ w : closedPoints X.left, w.1 ∉ U → ∀ i j : Fin n,
          u.val i j w = if i = j then 1 else 0) →
        ∀ x, f (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) = f x :=
  Iff.rfl

/-- The nilpotent part of the unipotent radical of the standard parabolic of
type `c`: strictly block-upper-triangular matrices. -/
def unipotentRadicalNilpotent {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if c.index i < c.index j then z i j else 0

/-- Unfolding of `unipotentRadicalNilpotent` as the displayed block-upper
entries. -/
theorem unipotentRadicalNilpotent_apply {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    unipotentRadicalNilpotent c z i j =
      if c.index i < c.index j then z i j else 0 := rfl

/-- A product of `m` strictly block-upper matrices can only have entries at
least `m` blocks above the diagonal. -/
theorem unipotentRadicalNilpotent_pow_apply_eq_zero {R : Type u} [CommRing R]
    {n : ℕ} (c : Composition n) (z : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (i j : Fin n) (h : (c.index j : ℕ) < (c.index i : ℕ) + m) :
    (unipotentRadicalNilpotent c z ^ m) i j = 0 := by
  induction m generalizing i j with
  | zero =>
    have hij : i ≠ j := by
      rintro rfl
      omega
    simp [Matrix.one_apply, hij]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hlj : c.index l < c.index j
    · have hz := ih i l (by change (c.index l : ℕ) < (c.index j : ℕ) at hlj; omega)
      rw [hz, zero_mul]
    · simp [unipotentRadicalNilpotent, hlj]

/-- The strictly block-upper part is nilpotent, including in rank zero. -/
theorem unipotentRadicalNilpotent_pow_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) :
    unipotentRadicalNilpotent c z ^ (n + 1) = 0 := by
  ext i j
  apply unipotentRadicalNilpotent_pow_apply_eq_zero
  have hj := (c.index j).isLt
  have hc := c.length_le
  omega

/-- The unipotent radical of the standard parabolic of type `c`, as a map
`Mₙ(R) → GLₙ(R)`. The inverse is the finite geometric series for a nilpotent
block-upper-triangular matrix. -/
def standardParabolicUnipotent {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) : GL (Fin n) R where
  val := 1 + unipotentRadicalNilpotent c z
  inv := ∑ k ∈ Finset.range (n + 1), (-unipotentRadicalNilpotent c z) ^ k
  val_inv := by
    have hnil : (-unipotentRadicalNilpotent c z) ^ (n + 1) = 0 := by
      rw [neg_pow, unipotentRadicalNilpotent_pow_eq_zero, mul_zero]
    simpa only [sub_neg_eq_add, hnil, sub_zero] using
      mul_neg_geom_sum (-unipotentRadicalNilpotent c z) (n + 1)
  inv_val := by
    have hnil : (-unipotentRadicalNilpotent c z) ^ (n + 1) = 0 := by
      rw [neg_pow, unipotentRadicalNilpotent_pow_eq_zero, mul_zero]
    simpa only [sub_neg_eq_add, hnil, sub_zero] using
      geom_sum_mul_neg (-unipotentRadicalNilpotent c z) (n + 1)

/-- The underlying matrix of `standardParabolicUnipotent c z` is `1` plus the
block-upper-triangular nilpotent part. -/
theorem standardParabolicUnipotent_apply {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) :
    (standardParabolicUnipotent c z).val =
      1 + unipotentRadicalNilpotent c z := rfl

/-- Index of a strict block-upper coordinate of the unipotent radical of the
standard parabolic of type `c`. -/
structure UnipotentCoordIndex {n : ℕ} (c : Composition n) where
  /-- The row index of the coordinate. -/
  row : Fin n
  /-- The column index of the coordinate. -/
  col : Fin n
  /-- The coordinate is strictly block-upper for `c`. -/
  block_lt : c.index row < c.index col

/-- Package a strictly block-upper pair as a unipotent coordinate index. -/
def UnipotentCoordIndex.of {n : ℕ} (c : Composition n) (row col : Fin n)
    (block_lt : c.index row < c.index col) : UnipotentCoordIndex c :=
  ⟨row, col, block_lt⟩

/-- The packaged pair is strictly block-upper for `c`. -/
theorem UnipotentCoordIndex.spec {n : ℕ} (c : Composition n)
    (p : UnipotentCoordIndex c) : c.index p.row < c.index p.col := p.block_lt

/-- The parameter group of the unipotent radical of type `c`: one copy of the
adele ring for each strict block-upper coordinate. -/
abbrev UnipotentCoords {n : ℕ} (c : Composition n) :=
  UnipotentCoordIndex c → adeleRing X

/-- Addition of unipotent coordinates is pointwise. -/
theorem unipotentCoords_add_apply {n : ℕ} (c : Composition n)
    (z w : UnipotentCoords X c) (p : UnipotentCoordIndex c) :
    (z + w) p = z p + w p := rfl

/-- Principal adeles on the unipotent parameter group of type `c`. -/
def principalUnipotentCoords {n : ℕ} (c : Composition n) :
    AddSubgroup (UnipotentCoords X c) where
  carrier := {z | ∀ p, z p ∈ principalAdeles X}
  add_mem' := by
    intro z w hz hw p
    exact (principalAdeles X).add_mem (hz p) (hw p)
  zero_mem' := by
    intro p
    exact (principalAdeles X).zero_mem
  neg_mem' := by
    intro z hz p
    exact (principalAdeles X).neg_mem (hz p)

/-- Membership in `principalUnipotentCoords` is pointwise principality. -/
theorem mem_principalUnipotentCoords {n : ℕ} (c : Composition n)
    (z : UnipotentCoords X c) :
    z ∈ principalUnipotentCoords X c ↔ ∀ p, z p ∈ principalAdeles X := Iff.rfl

/-- Realize unipotent coordinates as a matrix supported on strict block-upper
entries. -/
def unipotentCoordMatrix {n : ℕ} (c : Composition n)
    (z : UnipotentCoords X c) : Matrix (Fin n) (Fin n) (adeleRing X) :=
  fun i j ↦
    if h : c.index i < c.index j then z (UnipotentCoordIndex.of c i j h) else 0

/-- Unfolding of `unipotentCoordMatrix` as the displayed block-upper entries. -/
theorem unipotentCoordMatrix_apply {n : ℕ} (c : Composition n)
    (z : UnipotentCoords X c) (i j : Fin n) :
    unipotentCoordMatrix X c z i j =
      if h : c.index i < c.index j then
        z (UnipotentCoordIndex.of c i j h)
      else 0 := rfl

/-- Cuspidality for `GL (Fin n)`: the constant term along the unipotent radical
of every maximal proper standard parabolic is locally constant on the strict
block-upper coordinate group, and has vanishing finite sums over complete
representatives of `N(A) / N(K)`. -/
def IsCuspidalGL (n : ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) : Prop :=
  ∀ (x : GL (Fin n) (adeleRing X)) (c : Composition n),
    c.length = 2 →
      ∃ (U : AddSubgroup (UnipotentCoords X c))
        (s : Finset (UnipotentCoords X c)),
        (∀ z, ∀ u ∈ U,
            f (x * standardParabolicUnipotent c
                (unipotentCoordMatrix X c (z + u))) =
              f (x * standardParabolicUnipotent c
                (unipotentCoordMatrix X c z))) ∧
          IsCompleteReps (principalUnipotentCoords X c ⊔ U) s ∧
            ∑ a ∈ s,
              f (x * standardParabolicUnipotent c
                (unipotentCoordMatrix X c a)) = 0

/-- Unfold `GL (Fin n)` cuspidality into local constancy, complete
representatives, and vanishing sums on strict block-upper coordinates of
maximal proper standard parabolic radicals. -/
theorem isCuspidalGL_iff (n : ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) :
    IsCuspidalGL X n f ↔
      ∀ (x : GL (Fin n) (adeleRing X)) (c : Composition n),
        c.length = 2 →
          ∃ (U : AddSubgroup (UnipotentCoords X c))
            (s : Finset (UnipotentCoords X c)),
            (∀ z, ∀ u ∈ U,
                f (x * standardParabolicUnipotent c
                    (unipotentCoordMatrix X c (z + u))) =
                  f (x * standardParabolicUnipotent c
                    (unipotentCoordMatrix X c z))) ∧
              IsCompleteReps (principalUnipotentCoords X c ⊔ U) s ∧
                ∑ a ∈ s,
                  f (x * standardParabolicUnipotent c
                    (unipotentCoordMatrix X c a)) = 0 :=
  Iff.rfl

/-- `u ∈ GL(O_v)` lies in the principal congruence subgroup of level `m` when
every entry is congruent to the identity modulo `π_v^m`, i.e. has valuation at
most `exp (-m)`. -/
def IsPrincipalCongruence (n : ℕ) (v : closedPoints X.left) (m : ℕ)
    (u : GL (Fin n) (completionIntegers X v)) : Prop :=
  ∀ i j : Fin n,
    Valued.v ((u.val i j : completion X v) - (if i = j then 1 else 0)) ≤
      WithZero.exp (-(m : ℤ))

/-- Unfolding of the principal congruence condition as the displayed valuation
inequalities. -/
theorem isPrincipalCongruence_iff (n : ℕ) (v : closedPoints X.left) (m : ℕ)
    (u : GL (Fin n) (completionIntegers X v)) :
    IsPrincipalCongruence X n v m u ↔
      ∀ i j : Fin n,
        Valued.v ((u.val i j : completion X v) - (if i = j then 1 else 0)) ≤
          WithZero.exp (-(m : ℤ)) := Iff.rfl

/-- Simultaneous left invariance under the integral adelic congruence
subgroup with the prescribed exponents outside the open. -/
def IsLeftInvariantLevel (n : ℕ) (U : X.left.Opens)
    (level : closedPoints X.left → ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) : Prop :=
  ∀ (u : GL (Fin n) (integerAdeleRing X)),
    (∀ w : closedPoints X.left, w.1 ∉ U → ∀ i j : Fin n,
      Valued.v ((u.val i j w : completion X w) - (if i = j then 1 else 0)) ≤
        WithZero.exp (-(level w : ℤ))) →
    ∀ x, f (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) = f x

/-- Level invariance is simultaneous invariance under integral adelic
matrices satisfying the local congruence bounds outside the open. -/
theorem isLeftInvariantLevel_iff (n : ℕ) (U : X.left.Opens)
    (level : closedPoints X.left → ℕ) {Λ : Type v} [CommRing Λ]
    (f : GL (Fin n) (adeleRing X) → Λ) :
    IsLeftInvariantLevel X n U level f ↔
      ∀ (u : GL (Fin n) (integerAdeleRing X)),
        (∀ w : closedPoints X.left, w.1 ∉ U → ∀ i j : Fin n,
          Valued.v ((u.val i j w : completion X w) - (if i = j then 1 else 0)) ≤
            WithZero.exp (-(level w : ℤ))) →
        ∀ x, f (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) = f x :=
  Iff.rfl

/-- A cuspidal automorphic form for `GL (Fin n)` on `X`, unramified on the open
`U`, of finite level supported on `X \ U`, with values in the coefficient ring
`Λ`. -/
structure CuspFormGL (n : ℕ) (U : X.left.Opens) (Λ : Type v) [CommRing Λ] where
  /-- The underlying function `GL (Fin n) A → Λ`. -/
  toFun : GL (Fin n) (adeleRing X) → Λ
  /-- Right invariance under `GL (Fin n) K`. -/
  right_inv : IsRightInvariantGL X n toFun
  /-- Left invariance under `GL (Fin n) O_v` for closed points `v` of `U`. -/
  left_inv : IsLeftInvariantOn X n U toFun
  /-- Congruence exponents of a compact open level supported on `X \ U`. -/
  level : closedPoints X.left → ℕ
  /-- Left invariance under the principal congruence subgroup of `level` off
  `U`. -/
  level_inv : IsLeftInvariantLevel X n U level toFun
  /-- Vanishing of constant terms along maximal proper standard parabolic radicals. -/
  cuspidal : IsCuspidalGL X n toFun

namespace CuspFormGL

variable {X}
variable {n : ℕ} {U : X.left.Opens} {Λ : Type v} [CommRing Λ]

/-- Build a ramified `GL (Fin n)` cusp form from a function satisfying the
invariance and cuspidality laws, together with a compact open level on `X \ U`. -/
def of (toFun : GL (Fin n) (adeleRing X) → Λ)
    (right_inv : IsRightInvariantGL X n toFun)
    (left_inv : IsLeftInvariantOn X n U toFun)
    (level : closedPoints X.left → ℕ)
    (level_inv : IsLeftInvariantLevel X n U level toFun)
    (cuspidal : IsCuspidalGL X n toFun) : CuspFormGL X n U Λ where
  toFun := toFun
  right_inv := right_inv
  left_inv := left_inv
  level := level
  level_inv := level_inv
  cuspidal := cuspidal

/-- A ramified `GL (Fin n)` cusp form is right `K`-invariant, left `O_v`-invariant
on `U`, of finite level off `U`, and cuspidal along maximal proper parabolics. -/
theorem spec (φ : CuspFormGL X n U Λ) :
    IsRightInvariantGL X n φ.toFun ∧
      IsLeftInvariantOn X n U φ.toFun ∧
        IsLeftInvariantLevel X n U φ.level φ.toFun ∧
          IsCuspidalGL X n φ.toFun :=
    ⟨φ.right_inv, φ.left_inv, φ.level_inv, φ.cuspidal⟩

/-- The compact open level of `CuspFormGL.of` is the supplied exponent
function. -/
theorem of_level (toFun : GL (Fin n) (adeleRing X) → Λ)
    (right_inv : IsRightInvariantGL X n toFun)
    (left_inv : IsLeftInvariantOn X n U toFun)
    (level : closedPoints X.left → ℕ)
    (level_inv : IsLeftInvariantLevel X n U level toFun)
    (cuspidal : IsCuspidalGL X n toFun) :
    (of toFun right_inv left_inv level level_inv cuspidal).level = level :=
  rfl

/-- Ramified `GL (Fin n)` cusp forms are equal if their underlying functions
and levels agree. -/
theorem ext (φ ψ : CuspFormGL X n U Λ) (h : φ.toFun = ψ.toFun)
    (hlevel : φ.level = ψ.level) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  cases hlevel
  rfl

/-- Pointwise scalar multiplication of ramified `GL (Fin n)` cusp forms,
preserving the compact open level. -/
def smul (a : Λ) (φ : CuspFormGL X n U Λ) : CuspFormGL X n U Λ :=
  of (fun x ↦ a * φ.toFun x)
    (by
      intro x γ
      change a * φ.toFun (x * GeneralLinearGroup.map (adeleRing.algebraMap X) γ) =
        a * φ.toFun x
      rw [φ.right_inv x γ])
    (by
      intro u hu x
      change a * φ.toFun (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) =
        a * φ.toFun x
      rw [φ.left_inv u hu x])
    φ.level
    (by
      intro u hu x
      change a * φ.toFun (GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u * x) =
        a * φ.toFun x
      rw [φ.level_inv u hu x])
    (by
      intro x c hc
      obtain ⟨V, s, hV, hrep, hsum⟩ := φ.cuspidal x c hc
      refine ⟨V, s, ?_, hrep, ?_⟩
      · intro z u hu
        change a * φ.toFun
            (x * standardParabolicUnipotent c
              (unipotentCoordMatrix X c (z + u))) =
          a * φ.toFun
            (x * standardParabolicUnipotent c
              (unipotentCoordMatrix X c z))
        rw [hV z u hu]
      · change (∑ b ∈ s, a * φ.toFun
          (x * standardParabolicUnipotent c
            (unipotentCoordMatrix X c b))) = 0
        rw [← Finset.mul_sum, hsum]
        simp)

/-- The underlying function of `smul a φ` is `a` times `φ.toFun`. -/
theorem smul_toFun (a : Λ) (φ : CuspFormGL X n U Λ) :
    (smul a φ).toFun = fun x ↦ a * φ.toFun x := rfl

/-- Scalar multiplication preserves the compact open level. -/
theorem smul_level (a : Λ) (φ : CuspFormGL X n U Λ) :
    (smul a φ).level = φ.level := rfl

end CuspFormGL

/-- Complete representatives transport along an additive equivalence. -/
theorem IsCompleteReps.map_addEquiv {A B : Type*} [AddGroup A] [AddGroup B]
    {U : AddSubgroup A} {s : Finset A} (h : IsCompleteReps U s) (e : A ≃+ B) :
    IsCompleteReps (U.map e.toAddMonoidHom) (s.map e.toEquiv.toEmbedding) := by
  classical
  intro a
  obtain ⟨b, hb, huniq⟩ := h (e.symm a)
  refine ⟨e b, ⟨Finset.mem_map.mpr ⟨b, hb.1, rfl⟩, ?_⟩, ?_⟩
  · rw [AddSubgroup.mem_map_equiv]
    simpa using hb.2
  · intro b' hb'
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply huniq
    constructor
    · obtain ⟨b'', hb'', rfl⟩ := Finset.mem_map.mp hb'.1
      simpa using hb''
    · have hm := AddSubgroup.mem_map_equiv.mp hb'.2
      simpa using hm

/-- Singleton blocks assign each coordinate to its own block. -/
theorem unipotentRadical_ones_index_val (n : ℕ) (j : Fin n) :
    ((Composition.ones n).index j : ℕ) = j := by
  have h₁ := (Composition.ones n).sizeUpTo_index_le j
  have h₂ := (Composition.ones n).lt_sizeUpTo_index_succ j
  have h₃ := ((Composition.ones n).index j).isLt
  simp only [Composition.ones_length] at h₃
  simp only [Composition.ones_sizeUpTo, Fin.val_succ] at h₁ h₂
  omega

/-- The unique strictly upper coordinate in rank two. -/
def UnipotentCoordIndex.two : UnipotentCoordIndex (Composition.ones 2) :=
  ⟨0, 1, by
    change ((Composition.ones 2).index (0 : Fin 2) : ℕ) <
      ((Composition.ones 2).index (1 : Fin 2) : ℕ)
    simp only [unipotentRadical_ones_index_val]
    decide⟩

theorem UnipotentCoordIndex.eq_two (p : UnipotentCoordIndex (Composition.ones 2)) :
    p = UnipotentCoordIndex.two := by
  rcases p with ⟨row, col, hlt⟩
  have h : (row : ℕ) < col := by
    simpa only [Fin.lt_def, unipotentRadical_ones_index_val] using hlt
  have hr : row = 0 := Fin.ext (by have := col.isLt; omega)
  have hc : col = 1 := Fin.ext (by have := col.isLt; omega)
  subst row
  subst col
  rfl

/-- Rank-two unipotent parameters are the single upper-right adele. -/
def unipotentCoordsTwoEquiv : UnipotentCoords X (Composition.ones 2) ≃+ adeleRing X where
  toFun z := z UnipotentCoordIndex.two
  invFun a := fun _ ↦ a
  left_inv z := by
    funext p
    exact congrArg z (UnipotentCoordIndex.eq_two p).symm
  right_inv a := rfl
  map_add' z w := rfl

/-- The rank-two parameter equivalence preserves principal parameters. -/
theorem unipotentCoordsTwoEquiv_principal :
    (principalUnipotentCoords X (Composition.ones 2)).map
        (unipotentCoordsTwoEquiv X).toAddMonoidHom = principalAdeles X := by
  ext a
  rw [AddSubgroup.mem_map_equiv]
  change (∀ p : UnipotentCoordIndex (Composition.ones 2), a ∈ principalAdeles X) ↔
    a ∈ principalAdeles X
  exact ⟨fun h ↦ h UnipotentCoordIndex.two, fun h _ ↦ h⟩

/-- The explicit unipotent matrix in rank two is the usual upper-right shear. -/
theorem standardParabolicUnipotent_two (z : UnipotentCoords X (Composition.ones 2)) :
    standardParabolicUnipotent (Composition.ones 2)
        (unipotentCoordMatrix X (Composition.ones 2) z) =
      GeneralLinearGroup.upperRightHom (unipotentCoordsTwoEquiv X z) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardParabolicUnipotent, unipotentRadicalNilpotent, unipotentCoordMatrix,
      GeneralLinearGroup.upperRightHom_apply, Fin.lt_def,
      unipotentRadical_ones_index_val, unipotentCoordsTwoEquiv, UnipotentCoordIndex.two,
      UnipotentCoordIndex.of]

set_option maxHeartbeats 800000 in
/-- For `GL (Fin 2)`, vanishing of constant terms along proper standard
parabolic radicals agrees with `IsCuspidal`. -/
theorem isCuspidalGL_two_iff {Λ : Type u} [CommRing Λ]
    [Invertible (ringChar k : Λ)]
    (f : GL (Fin 2) (adeleRing X) → Λ) :
    IsCuspidalGL X 2 f ↔ IsCuspidal X f := by
  classical
  let e := unipotentCoordsTwoEquiv X
  have hmatrix (a : UnipotentCoords X (Composition.ones 2)) :
      standardParabolicUnipotent (Composition.ones 2)
          (unipotentCoordMatrix X (Composition.ones 2) a) =
        GeneralLinearGroup.upperRightHom (e a) := standardParabolicUnipotent_two X a
  constructor
  · intro h x
    obtain ⟨U, s, hU, hrep, hsum⟩ := h x (Composition.ones 2) (by simp)
    refine ⟨U.map e.toAddMonoidHom, s.map e.toEquiv.toEmbedding, ?_, ?_, ?_⟩
    · intro z u hu
      obtain ⟨u', hu', rfl⟩ := AddSubgroup.mem_map.mp hu
      have hz := hU (e.symm z) u' hu'
      change f (x * GeneralLinearGroup.upperRightHom (z + e u')) =
        f (x * GeneralLinearGroup.upperRightHom z)
      simpa only [hmatrix, map_add, e.apply_symm_apply] using hz
    · have hr := hrep.map_addEquiv e
      rwa [AddSubgroup.map_sup, unipotentCoordsTwoEquiv_principal] at hr
    · rw [Finset.sum_map]
      change (∑ a ∈ s, f (x * GeneralLinearGroup.upperRightHom (e a))) = 0
      simpa only [hmatrix] using hsum
  · intro h x c hc
    have hc' : c = Composition.ones 2 := Composition.eq_ones_iff_length.mpr hc
    subst c
    obtain ⟨U, s, hU, hrep, hsum⟩ := h x
    have hprincipal : (principalAdeles X).map e.symm.toAddMonoidHom =
        principalUnipotentCoords X (Composition.ones 2) := by
      ext z
      rw [AddSubgroup.mem_map_equiv]
      change z UnipotentCoordIndex.two ∈ principalAdeles X ↔
        ∀ p, z p ∈ principalAdeles X
      constructor
      · intro hz p
        rw [UnipotentCoordIndex.eq_two p]
        exact hz
      · intro hz
        exact hz UnipotentCoordIndex.two
    refine ⟨U.map e.symm.toAddMonoidHom, s.map e.symm.toEquiv.toEmbedding, ?_, ?_, ?_⟩
    · intro z u hu
      obtain ⟨u', hu', rfl⟩ := AddSubgroup.mem_map.mp hu
      have hz := hU (e z) u' hu'
      simp only [hmatrix]
      change f (x * GeneralLinearGroup.upperRightHom (e (z + e.symm u'))) =
        f (x * GeneralLinearGroup.upperRightHom (e z))
      simpa only [map_add, e.apply_symm_apply] using hz
    · have hr := hrep.map_addEquiv e.symm
      rwa [AddSubgroup.map_sup, hprincipal] at hr
    · rw [Finset.sum_map]
      simp only [hmatrix]
      change (∑ a ∈ s, f (x * GeneralLinearGroup.upperRightHom (e (e.symm a)))) = 0
      simpa only [e.apply_symm_apply] using hsum

/-- An unramified `GL (Fin 2)` cusp form is a `CuspFormGL` on the full open
`⊤`, of trivial level. -/
def UnramifiedCuspForm.toCuspFormGL {Λ : Type u} [CommRing Λ] [Fintype k]
    [Invertible (ringChar k : Λ)] (φ : UnramifiedCuspForm X Λ) :
    CuspFormGL X 2 ⊤ Λ :=
  CuspFormGL.of φ.toFun
    (by
      intro x γ
      rw [← functionFieldGL_apply X γ]
      exact φ.right_inv x γ)
    (by
      intro u hu x
      exact φ.left_inv u x)
    (fun _ : closedPoints X.left ↦ 0)
    (by
      intro u hu x
      exact φ.left_inv u x)
    ((isCuspidalGL_two_iff X φ.toFun).mpr φ.cuspidal)


end AlgebraicGeometry.SchemeOverField
