module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Comparison.ScalarExtension

@[expose] public section

/-!
# Equation 15.100.1.1

@stack 0E1X

Equation 15.100.1.1 (Stacks `0E1X`) is the source-facing comparison
`RHom_R(K, M) ⊗ᴸ[R] R' ⟶ RHom_R' (K ⊗ᴸ[R] R', M ⊗ᴸ[R] R')` attached to Lemma 15.100.1.
The canonical `RHom.BaseChange.ScalarExtension.comparison` is the coherent bifunctor
transformation, and `comparisonApp` is precisely its component at `(K, M)`.
-/

@[stacks 0E1X "15.100.1.1 scalar-extension RHom comparison"]
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp

/- The comparison is natural in both derived arguments. -/
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparison

#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonOfWitness
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonOfWitness_app
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonOfWitness_transpose
-- Independent ring and module-carrier universes, with the scalar-extension witness retained.
#check @CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.At.comparison

section IndependentUniverses
universe r s v
open CategoryTheory CategoryTheory.DerivedCategory.InternalHom
variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable (w : (ModuleCat.extendScalarsToDerived.{r, s, v} σ).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
variable [MonoidalCategory (RHom.At.Derived.{r, v} (R := R))]
variable [MonoidalCategory (RHom.At.Derived.{s, max s v} (R := S))]
variable [RHom.At.Has.{r, v} (R := R)] [RHom.At.Has.{s, max s v} (R := S)]
variable (M : RHom.At.BifunctorComparison (R := R))
variable (M' : RHom.At.BifunctorComparison (R := S))
variable (T : RHom.BaseChange.ScalarExtension.At.TensorComparison σ (hasLeftDerived := w))
#check RHom.BaseChange.ScalarExtension.At.comparison σ M M' T (hasLeftDerived := w)
end IndependentUniverses
