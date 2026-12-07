module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Computations
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Properties of Cartan--Eilenberg Resolutions

This module exposes the boundedness, exactness, injectivity, and support
properties of the columns of a Cartan--Eilenberg resolution.
-/

open CategoryTheory Limits HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}

/-- Every vertical column of a Cartan--Eilenberg resolution is zero in negative degrees. -/
@[stacks 015H "boundedness of Cartan-Eilenberg columns"]
instance Column.isStrictlyGE (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsStrictlyGE (I.column p) 0 := by
  exact CochainComplex.isStrictlyGE_of_iso (Column.resolutionIso I p) 0

/-- The underlying double complex is horizontally zero below some degree. -/
@[stacks 015H "horizontal boundedness of a Cartan-Eilenberg double complex"]
theorem Bicomplex.exists_isStrictlyGE (I : CartanEilenbergResolution K) :
    ∃ p : ℤ, CochainComplex.IsStrictlyGE I.bicomplex p := by
  exact I.horizontalPlus

/-- Every vertical column of a Cartan--Eilenberg resolution is K-injective. -/
@[stacks 015H "K-injectivity of Cartan-Eilenberg columns"]
instance Column.isKInjective (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsKInjective (I.column p) := by
  letI := CochainComplex.isKInjective_of_injective
    (I.columnResolution p).cochainComplex 0
  exact CochainComplex.isKInjective_of_iso (Column.resolutionIso I p)

/-- Every term of a vertical column of a Cartan--Eilenberg resolution is injective. -/
@[stacks 015H "injectivity of Cartan-Eilenberg bidegree terms"]
instance Column.injective (I : CartanEilenbergResolution K) (p q : ℤ) :
    Injective ((I.column p).X q) := by
  exact Injective.of_iso (Column.resolutionEvalIso I p q) inferInstance

/-- A vertical column of a Cartan--Eilenberg resolution vanishes in every negative degree. -/
theorem Column.isZero_of_lt_zero (I : CartanEilenbergResolution K) (p q : ℤ) (hq : q < 0) :
    IsZero ((I.column p).X q) := by
  exact CochainComplex.isZero_of_isStrictlyGE (I.column p) 0 q hq

/-- A vertical column of a Cartan--Eilenberg resolution is exact in every positive degree. -/
theorem Column.exactAt_succ (I : CartanEilenbergResolution K) (p : ℤ) (q : ℕ) :
    (I.column p).ExactAt (Int.ofNat (q + 1)) := by
  letI := CochainComplex.isLE_of_iso (Column.resolutionIso I p) 0
  exact CochainComplex.exactAt_of_isLE (I.column p) 0 _ (by
    change (0 : ℤ) < ((q + 1 : ℕ) : ℤ)
    omega)

/-- A vertical column of a Cartan--Eilenberg resolution is exact at every positive degree. -/
theorem Column.exactAt_of_pos (I : CartanEilenbergResolution K) (p q : ℤ) (hq : 0 < q) :
    (I.column p).ExactAt q := by
  letI := CochainComplex.isLE_of_iso (Column.resolutionIso I p) 0
  exact CochainComplex.exactAt_of_isLE (I.column p) 0 q hq

/-- Every cycles column of a Cartan--Eilenberg resolution is K-injective. -/
instance Cycles.isKInjective (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsKInjective (I.cyclesColumn p) := by
  letI := CochainComplex.isKInjective_of_injective
    (I.cyclesResolution p).cochainComplex 0
  exact CochainComplex.isKInjective_of_iso (Cycles.resolutionIso I p)

/-- Every image column of a Cartan--Eilenberg resolution is K-injective. -/
instance Image.isKInjective (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsKInjective (I.imageColumn p) := by
  letI := CochainComplex.isKInjective_of_injective
    (I.imageResolution p).cochainComplex 0
  exact CochainComplex.isKInjective_of_iso (Image.resolutionIso I p)

/-- Every horizontal-homology column of a Cartan--Eilenberg resolution is K-injective. -/
instance Homology.isKInjective (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsKInjective (I.homologyColumn p) := by
  letI := CochainComplex.isKInjective_of_injective
    (I.homologyResolution p).cochainComplex 0
  exact CochainComplex.isKInjective_of_iso (Homology.resolutionIso I p)

/-- Every cycles column is zero in negative vertical degrees. -/
instance Cycles.isStrictlyGE (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsStrictlyGE (I.cyclesColumn p) 0 := by
  exact CochainComplex.isStrictlyGE_of_iso (Cycles.resolutionIso I p) 0

/-- Every image column is zero in negative vertical degrees. -/
instance Image.isStrictlyGE (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsStrictlyGE (I.imageColumn p) 0 := by
  exact CochainComplex.isStrictlyGE_of_iso (Image.resolutionIso I p) 0

/-- Every horizontal-homology column is zero in negative vertical degrees. -/
instance Homology.isStrictlyGE (I : CartanEilenbergResolution K) (p : ℤ) :
    CochainComplex.IsStrictlyGE (I.homologyColumn p) 0 := by
  exact CochainComplex.isStrictlyGE_of_iso (Homology.resolutionIso I p) 0

/-- Every term of a cycles column is injective. -/
instance Cycles.injective (I : CartanEilenbergResolution K) (p q : ℤ) :
    Injective ((I.cyclesColumn p).X q) := by
  exact Injective.of_iso (Cycles.resolutionEvalIso I p q) inferInstance

/-- Every term of an image column is injective. -/
instance Image.injective (I : CartanEilenbergResolution K) (p q : ℤ) :
    Injective ((I.imageColumn p).X q) := by
  exact Injective.of_iso (Image.resolutionEvalIso I p q) inferInstance

/-- Every term of a horizontal-homology column is injective. -/
instance Homology.injective (I : CartanEilenbergResolution K) (p q : ℤ) :
    Injective ((I.homologyColumn p).X q) := by
  exact Injective.of_iso (Homology.resolutionEvalIso I p q) inferInstance

/-- Horizontal cycles in every row of a Cartan--Eilenberg resolution are injective. -/
instance Row.cyclesInjective (I : CartanEilenbergResolution K) (q p : ℤ) :
    Injective (Row.cycles I q p) := by
  exact Injective.of_iso (Cycles.resolutionToRow I q p) inferInstance

/-- Horizontal differential images in every row of a Cartan--Eilenberg resolution are
injective. -/
instance Row.imageInjective (I : CartanEilenbergResolution K) (q p : ℤ) :
    Injective (Row.image I q p) := by
  exact Injective.of_iso (Image.resolutionToRow I q p) inferInstance

/-- Horizontal homology objects in every row of a Cartan--Eilenberg resolution are injective. -/
instance Row.homologyInjective (I : CartanEilenbergResolution K) (q p : ℤ) :
    Injective (Row.homology I q p) := by
  exact Injective.of_iso (Homology.resolutionToRow I q p) inferInstance

/-- A cycles column vanishes in every negative degree. -/
theorem Cycles.isZero_of_lt_zero
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : q < 0) :
    IsZero ((I.cyclesColumn p).X q) := by
  exact CochainComplex.isZero_of_isStrictlyGE (I.cyclesColumn p) 0 q hq

/-- An image column vanishes in every negative degree. -/
theorem Image.isZero_of_lt_zero
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : q < 0) :
    IsZero ((I.imageColumn p).X q) := by
  exact CochainComplex.isZero_of_isStrictlyGE (I.imageColumn p) 0 q hq

/-- A horizontal-homology column vanishes in every negative degree. -/
theorem Homology.isZero_of_lt_zero
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : q < 0) :
    IsZero ((I.homologyColumn p).X q) := by
  exact CochainComplex.isZero_of_isStrictlyGE (I.homologyColumn p) 0 q hq

/-- A cycles column is exact at every positive degree. -/
theorem Cycles.exactAt_of_pos
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : 0 < q) :
    (I.cyclesColumn p).ExactAt q := by
  letI := CochainComplex.isLE_of_iso (Cycles.resolutionIso I p) 0
  exact CochainComplex.exactAt_of_isLE (I.cyclesColumn p) 0 q hq

/-- An image column is exact at every positive degree. -/
theorem Image.exactAt_of_pos
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : 0 < q) :
    (I.imageColumn p).ExactAt q := by
  letI := CochainComplex.isLE_of_iso (Image.resolutionIso I p) 0
  exact CochainComplex.exactAt_of_isLE (I.imageColumn p) 0 q hq

/-- A horizontal-homology column is exact at every positive degree. -/
theorem Homology.exactAt_of_pos
    (I : CartanEilenbergResolution K) (p q : ℤ) (hq : 0 < q) :
    (I.homologyColumn p).ExactAt q := by
  letI := CochainComplex.isLE_of_iso (Homology.resolutionIso I p) 0
  exact CochainComplex.exactAt_of_isLE (I.homologyColumn p) 0 q hq

/-- The underlying double complex has finite support on every cohomological antidiagonal. -/
@[stacks 015J "finite support of the Cartan-Eilenberg double complex"]
theorem Bicomplex.support_finite (I : CartanEilenbergResolution K) :
    HomologicalComplex₂.AntidiagonalSupport.Finite I.bicomplex := by
  obtain ⟨a, ha⟩ := I.horizontalPlus
  letI : CochainComplex.IsStrictlyGE I.bicomplex a := ha
  intro n
  refine (Set.finite_Icc a n).subset ?_
  intro p hp
  change ¬ IsZero ((I.column p).X (n - p)) at hp
  constructor
  · by_contra h
    have hz := CochainComplex.isZero_of_isStrictlyGE I.bicomplex a p (by omega)
    exact hp ((HomologicalComplex.eval A (ComplexShape.up ℤ) (n - p)).map_isZero hz)
  · by_contra h
    exact hp (Column.isZero_of_lt_zero I p (n - p) (by omega))

end CochainComplex.CartanEilenbergResolution
