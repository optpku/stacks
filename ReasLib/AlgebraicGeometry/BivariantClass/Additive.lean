module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

private theorem pointwise_cap_ext
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p : ℤ} {c d : BivariantClass delta f p}
    (h : (c.cap : CapFamily delta f p) = (d.cap : CapFamily delta f p)) : c = d := by
  cases c with
  | mk cap₁ proper₁ flat₁ gysin₁ =>
    cases d with
    | mk cap₂ proper₂ flat₂ gysin₂ =>
      change @cap₁ = @cap₂ at h
      cases h
      rfl

private theorem pointwise_zero_heq {ι : Type*} (A : ι → Type*) [∀ i, Zero (A i)]
    {i j : ι} (h : i = j) : HEq (0 : A i) (0 : A j) := by
  cases h
  rfl

private theorem pointwise_add_heq {ι : Type*} (A : ι → Type*) [∀ i, Add (A i)]
    {i j : ι} (h : i = j) {a b : A i} {c d : A j}
    (ha : HEq a c) (hb : HEq b d) : HEq (a + b) (c + d) := by
  cases h
  cases ha
  cases hb
  rfl

private theorem pointwise_neg_heq {ι : Type*} (A : ι → Type*) [∀ i, Neg (A i)]
    {i j : ι} (h : i = j) {a : A i} {b : A j}
    (ha : HEq a b) : HEq (-a) (-b) := by
  cases h
  cases ha
  rfl

/-- The bivariant class whose cap maps are pointwise zero. -/
def pointwiseZero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) : BivariantClass delta f p where
  cap := fun {_ _} _ _ _ _ _ _ _ _ ↦ 0
  map_proper := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner _ _ k alpha
    simp
  pullback_flat := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner r _ _ _ _ k alpha
    simp only [AddMonoidHom.zero_apply, map_zero]
    exact pointwise_zero_heq (fun q ↦ RelativeChow delta X'' q) (by omega)
  gysin_cartier := by
    intro X' Y' _ _ i f' g _ outer ℒY _ sY
    dsimp only
    intro _ f'' inner k alpha
    simp only [AddMonoidHom.zero_apply, map_zero]
    exact pointwise_zero_heq
      (fun q ↦ RelativeChow delta
        (Over.mk (Scheme.zeroSchemeι
          ((Scheme.Modules.pullback f'.left).obj ℒY)
          (Scheme.Modules.sectionsPullback f'.left ℒY sY) ≫ X'.hom)) q) (by omega)

/-- Pointwise addition of bivariant classes. -/
def pointwiseAdd
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c d : BivariantClass delta f p) :
    BivariantClass delta f p where
  cap := fun {_ _} _ _ i f' g _ square k ↦
    c.cap i f' g square k + d.cap i f' g square k
  map_proper := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner _ _ k alpha
    simpa only [AddMonoidHom.add_apply, map_add] using
      congrArg₂ (· + ·) (c.map_proper i f' g outer j f'' h inner k alpha)
        (d.map_proper i f' g outer j f'' h inner k alpha)
  pullback_flat := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner r _ _ _ _ k alpha
    simpa only [AddMonoidHom.add_apply, map_add] using
      pointwise_add_heq (fun q ↦ RelativeChow delta X'' q) (by omega)
        (c.pullback_flat i f' g outer j f'' h inner r k alpha)
        (d.pullback_flat i f' g outer j f'' h inner r k alpha)
  gysin_cartier := by
    intro X' Y' _ _ i f' g _ outer ℒY _ sY
    dsimp only
    intro _ f'' inner k alpha
    simpa only [AddMonoidHom.add_apply, map_add] using
      pointwise_add_heq
        (fun q ↦ RelativeChow delta
          (Over.mk (Scheme.zeroSchemeι
            ((Scheme.Modules.pullback f'.left).obj ℒY)
            (Scheme.Modules.sectionsPullback f'.left ℒY sY) ≫ X'.hom)) q) (by omega)
        (c.gysin_cartier i f' g outer ℒY sY f'' inner k alpha)
        (d.gysin_cartier i f' g outer ℒY sY f'' inner k alpha)

/-- Pointwise negation of a bivariant class. -/
def pointwiseNeg
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) :
    BivariantClass delta f p where
  cap := fun {_ _} _ _ i f' g _ square k ↦ -c.cap i f' g square k
  map_proper := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner _ _ k alpha
    simpa only [AddMonoidHom.neg_apply, map_neg] using
      congrArg Neg.neg (c.map_proper i f' g outer j f'' h inner k alpha)
  pullback_flat := by
    intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' h inner r _ _ _ _ k alpha
    simpa only [AddMonoidHom.neg_apply, map_neg] using
      pointwise_neg_heq (fun q ↦ RelativeChow delta X'' q) (by omega)
        (c.pullback_flat i f' g outer j f'' h inner r k alpha)
  gysin_cartier := by
    intro X' Y' _ _ i f' g _ outer ℒY _ sY
    dsimp only
    intro _ f'' inner k alpha
    simpa only [AddMonoidHom.neg_apply, map_neg] using
      pointwise_neg_heq
        (fun q ↦ RelativeChow delta
          (Over.mk (Scheme.zeroSchemeι
            ((Scheme.Modules.pullback f'.left).obj ℒY)
            (Scheme.Modules.sectionsPullback f'.left ℒY sY) ≫ X'.hom)) q) (by omega)
        (c.gysin_cartier i f' g outer ℒY sY f'' inner k alpha)

-- Generate unfolding equations in their defining module, rather than in consumers.
attribute [local simp] pointwiseZero pointwiseAdd pointwiseNeg

/-- Repeated pointwise addition of a bivariant class. -/
def pointwiseNsmul
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) :
    ℕ → BivariantClass delta f p
  | 0 => pointwiseZero delta f p
  | n + 1 => pointwiseAdd delta f p (pointwiseNsmul delta f p c n) c

/-- Signed repeated pointwise addition of a bivariant class. -/
def pointwiseZsmul
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) :
    ℤ → BivariantClass delta f p
  | .ofNat n => pointwiseNsmul delta f p c n
  | .negSucc n => pointwiseNeg delta f p (pointwiseNsmul delta f p c (n + 1))

/-- The explicit pointwise additive commutative group on bivariant classes. -/
@[reducible]
def pointwiseAddCommGroup
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) : AddCommGroup (BivariantClass delta f p) where
  zero := pointwiseZero delta f p
  add := pointwiseAdd delta f p
  neg := pointwiseNeg delta f p
  sub := fun c d ↦ pointwiseAdd delta f p c (pointwiseNeg delta f p d)
  zero_add := by
    intro c
    apply pointwise_cap_ext delta
    funext X' Y' _ _ i f' g _ square k
    exact zero_add _
  add_zero := by
    intro c
    apply pointwise_cap_ext delta
    funext X' Y' _ _ i f' g _ square k
    exact add_zero _
  add_assoc := by
    intro a b c
    apply pointwise_cap_ext delta
    funext X' Y' _ _ i f' g _ square k
    exact add_assoc _ _ _
  add_comm := by
    intro c d
    apply pointwise_cap_ext delta
    funext X' Y' _ _ i f' g _ square k
    exact add_comm _ _
  neg_add_cancel := by
    intro c
    apply pointwise_cap_ext delta
    funext X' Y' _ _ i f' g _ square k
    exact neg_add_cancel _
  sub_eq_add_neg := by intros; rfl
  nsmul := fun n c ↦ pointwiseNsmul delta f p c n
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := fun n c ↦ pointwiseZsmul delta f p c n
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

/-- Bivariant classes form an additive commutative group under pointwise operations. -/
instance instAddCommGroup
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) : AddCommGroup (BivariantClass delta f p) :=
  pointwiseAddCommGroup delta f p

/-- The cap map of the pointwise-zero bivariant class is zero. -/
theorem pointwiseZero_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    [LocallyOfFiniteType g.left] (square : IsPullback i.left f'.left f.left g.left)
    (k : ℤ) : (pointwiseZero delta f p).cap i f' g square k = 0 := rfl

/-- The cap map of a pointwise sum is the sum of the cap maps. -/
theorem pointwiseAdd_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c d : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (pointwiseAdd delta f p c d).cap i f' g square k =
      c.cap i f' g square k + d.cap i f' g square k := rfl

/-- The cap map of a pointwise negative is the negative of the cap map. -/
theorem pointwiseNeg_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (pointwiseNeg delta f p c).cap i f' g square k = -c.cap i f' g square k := rfl

end AlgebraicGeometry.BivariantClass
