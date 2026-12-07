module

public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Basic

@[expose] public section

/-!
# Quotients of normalization stalks

This leaf packages the quotient of a normalization pushforward stalk by the
source local ring, together with its length and module-category views.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Stalk

namespace SourceImageQuotient

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- An actual algebra equivalence carries the image of the base ring to the
image of the base ring. Injectivity of the base-ring maps is not required. -/
theorem map_range (e : A ≃ₐ[R] B) :
    (Algebra.linearMap R A).range.map e.toLinearEquiv.toLinearMap =
      (Algebra.linearMap R B).range := by
  have h : e.toLinearEquiv.toLinearMap.comp (Algebra.linearMap R A) =
      Algebra.linearMap R B := LinearMap.ext fun r ↦ e.commutes r
  rw [← LinearMap.range_comp, h]

/-- An explicit comparison of the quotients by the images of the base ring.
Its forward and inverse maps are induced by `e` and `e.symm`, respectively. -/
def equiv (e : A ≃ₐ[R] B) :
    (A ⧸ (Algebra.linearMap R A).range) ≃ₗ[R]
      (B ⧸ (Algebra.linearMap R B).range) :=
  Submodule.Quotient.equiv _ _ e.toLinearEquiv (map_range e)

@[simp]
theorem equiv_mk (e : A ≃ₐ[R] B) (a : A) :
    equiv e (Submodule.Quotient.mk a) = Submodule.Quotient.mk (e a) := rfl

@[simp]
theorem equiv_symm_mk (e : A ≃ₐ[R] B) (b : B) :
    (equiv e).symm (Submodule.Quotient.mk b) = Submodule.Quotient.mk (e.symm b) := rfl

/-- The extended lengths agree, including when either length is infinite. -/
theorem length_eq (e : A ≃ₐ[R] B) :
    Module.length R (A ⧸ (Algebra.linearMap R A).range) =
      Module.length R (B ⧸ (Algebra.linearMap R B).range) :=
  (equiv e).length_eq

end SourceImageQuotient

variable (X : Scheme.{u})
variable [QuasiCompact (genericPointSpectrumCoproductTo X)]
variable [QuasiSeparated (genericPointSpectrumCoproductTo X)]

/-- The quotient `(ν_*𝒪_{X^ν})_x / 𝒪_{X,x}`. -/
noncomputable abbrev pushforwardQuotient (x : X) : Type u :=
  pushforward X x ⧸
    (Algebra.linearMap (X.presheaf.stalk x) (pushforward X x)).range

/-- The module length of `(ν_*𝒪_{X^ν})_x / 𝒪_{X,x}` over `𝒪_{X,x}`. -/
noncomputable abbrev pushforwardQuotientLength (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (pushforwardQuotient X x)

/-- The quotient of the integral closure in the total quotient ring of the
reduced source stalk by the image of the original source stalk. -/
noncomputable abbrev reducedIntegralClosureQuotient (x : X) : Type u :=
  reducedIntegralClosure X x ⧸
    (Algebra.linearMap (X.presheaf.stalk x) (reducedIntegralClosure X x)).range

/-- The extended length of the reduced integral-closure quotient, measured
over the original source stalk. No finiteness hypothesis is imposed. -/
noncomputable abbrev reducedIntegralClosureQuotientLength (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (reducedIntegralClosureQuotient X x)

/-- An actual source-stalk algebra equivalence induces an explicit quotient
comparison. No equivalence is selected from an existence theorem. -/
noncomputable def pushforwardQuotientEquivOfAlgEquiv (x : X)
    (e : pushforward X x ≃ₐ[X.presheaf.stalk x] reducedIntegralClosure X x) :
    pushforwardQuotient X x ≃ₗ[X.presheaf.stalk x] reducedIntegralClosureQuotient X x :=
  SourceImageQuotient.equiv e

@[simp]
theorem pushforwardQuotientEquivOfAlgEquiv_mk (x : X)
    (e : pushforward X x ≃ₐ[X.presheaf.stalk x] reducedIntegralClosure X x)
    (a : pushforward X x) :
    pushforwardQuotientEquivOfAlgEquiv X x e (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (e a) := rfl

@[simp]
theorem pushforwardQuotientEquivOfAlgEquiv_symm_mk (x : X)
    (e : pushforward X x ≃ₐ[X.presheaf.stalk x] reducedIntegralClosure X x)
    (b : reducedIntegralClosure X x) :
    (pushforwardQuotientEquivOfAlgEquiv X x e).symm (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (e.symm b) := rfl

/-- The quotient `(ν_*𝒪_{X^ν})_x / 𝒪_{X,x}` as an object of the source stalk module category. -/
noncomputable abbrev pushforwardQuotientModule (x : X) :
    ModuleCat.{u} (RingCat.of (X.presheaf.stalk x)) :=
  ModuleCat.of (RingCat.of (X.presheaf.stalk x)) (pushforwardQuotient X x)

end AlgebraicGeometry.Scheme.Normalization.Stalk
