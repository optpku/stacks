module

public import stacks_project.Chap42.Remark_42_33_5_Bivariant
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- The pointwise-zero class has zero cap map. -/
theorem zeroClass_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    [LocallyOfFiniteType g.left] (square : IsPullback i.left f'.left f.left g.left)
    (k : ℤ) : (pointwiseZero delta f p).cap i f' g square k = 0 := rfl

/-- Pointwise addition evaluates as addition of cap maps. -/
theorem addClass_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c d : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (pointwiseAdd delta f p c d).cap i f' g square k =
      c.cap i f' g square k + d.cap i f' g square k := rfl

/-- Pointwise negation evaluates as negation of the cap map. -/
theorem negClass_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (pointwiseNeg delta f p c).cap i f' g square k = -c.cap i f' g square k := rfl

/-- Repeated addition starts with the pointwise-zero bivariant class. -/
theorem nsmulClass_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) :
    pointwiseNsmul delta f p c 0 = pointwiseZero delta f p := rfl

/-- Repeated addition at a successor adds one more copy. -/
theorem nsmulClass_succ
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) (n : ℕ) :
    pointwiseNsmul delta f p c (n + 1) =
      pointwiseAdd delta f p (pointwiseNsmul delta f p c n) c := rfl

/-- Signed repeated addition agrees with natural repeated addition on nonnegative integers. -/
theorem zsmulClass_ofNat
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p) (n : ℕ) :
    pointwiseZsmul delta f p c n = pointwiseNsmul delta f p c n := rfl

/-- The cap map of the zero bivariant class is zero. -/
theorem cap_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    [LocallyOfFiniteType g.left] (square : IsPullback i.left f'.left f.left g.left)
    (k : ℤ) : (0 : BivariantClass delta f p).cap i f' g square k = 0 := rfl

/-- The cap map of a sum of bivariant classes is the pointwise sum. -/
theorem cap_add
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c d : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (c + d).cap i f' g square k = c.cap i f' g square k + d.cap i f' g square k := rfl

/-- The cap map of the negative of a bivariant class is the pointwise negative. -/
theorem cap_neg
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (-c).cap i f' g square k = -c.cap i f' g square k := rfl

/-- The cap map of a difference of bivariant classes is the pointwise difference. -/
theorem cap_sub
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (p : ℤ) (c d : BivariantClass delta f p)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (k : ℤ) :
    (c - d).cap i f' g square k = c.cap i f' g square k - d.cap i f' g square k := by
  change c.cap i f' g square k + -d.cap i f' g square k = _
  exact (sub_eq_add_neg _ _).symm

end AlgebraicGeometry.BivariantClass
