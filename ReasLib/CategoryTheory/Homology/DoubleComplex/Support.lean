module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.Functor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Support Conditions for Double Complexes

This narrow leaf records support predicates which depend only on the objects of a double complex.
It deliberately does not import total complexes, filtrations, or spectral sequences.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The nonzero horizontal indices on the antidiagonal of total degree `n`. -/
@[stacks 0132 "antidiagonal support of a double complex"]
def antidiagonalSupport (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) : Set ℤ :=
  {p : ℤ | ¬ IsZero ((K.X p).X (n - p))}

/-- Every antidiagonal of a cohomological double complex has finite nonzero support. -/
@[stacks 0132 "finite antidiagonal support of a double complex"]
def AntidiagonalSupport.Finite (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) : Prop :=
  ∀ n : ℤ, (K.antidiagonalSupport n).Finite

namespace AntidiagonalSupport.Finite

variable {D : Type*} [Category D] [HasZeroMorphisms D]

/-- Upper bounds on the outer index and uniformly on the inner index force finite support:
the antidiagonal of degree `n` is contained in the integer interval `[n - b, a]`. -/
@[stacks 0132 "finite antidiagonal support from upper bounds"]
theorem of_upperBounds {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} (a b : ℤ)
    (h₁ : ∀ p : ℤ, a < p → IsZero (K.X p))
    (h₂ : ∀ p q : ℤ, b < q → IsZero ((K.X p).X q)) :
    AntidiagonalSupport.Finite K := by
  intro n
  apply (Set.finite_Icc (n - b) a).subset
  intro p hp
  constructor
  · by_contra! h
    exact hp (h₂ p (n - p) (by omega))
  · by_contra! h
    exact hp ((HomologicalComplex.eval C (up ℤ) (n - p)).map_isZero (h₁ p h))

/-- Applying a zero-morphism-preserving functor termwise to a double complex preserves finite
antidiagonal support.

This is the cohomological facade of `Total.Support.Finite.map`.
-/
@[stacks 0132 "functoriality of finite antidiagonal support"]
theorem map {K : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (hfin : AntidiagonalSupport.Finite K) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    AntidiagonalSupport.Finite
      ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj K) := by
  intro n
  apply (hfin n).subset
  intro p hp hz
  exact hp (F.map_isZero hz)

/-- Swapping the two indices of a double complex preserves finite antidiagonal support. -/
@[stacks 0132 "flip of finite antidiagonal support"]
theorem flip {K : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (hfin : AntidiagonalSupport.Finite K) : AntidiagonalSupport.Finite K.flip := by
  intro n
  apply ((hfin n).image (fun p : ℤ ↦ n - p)).subset
  intro p hp
  refine ⟨n - p, ?_, by dsimp; omega⟩
  have he : n - (n - p) = p := by omega
  change ¬ IsZero ((K.X (n - p)).X p) at hp
  simpa only [antidiagonalSupport, Set.mem_setOf_eq, he] using hp

/-- Finite antidiagonal support is invariant under swapping the two indices. -/
@[stacks 0132 "flip invariance of finite antidiagonal support"]
theorem flip_iff (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    AntidiagonalSupport.Finite K.flip ↔ AntidiagonalSupport.Finite K :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

end AntidiagonalSupport.Finite

end HomologicalComplex₂
