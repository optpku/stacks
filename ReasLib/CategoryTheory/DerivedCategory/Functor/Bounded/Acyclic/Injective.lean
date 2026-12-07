module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.ComputesAt
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Injective Objects as Right-Acyclic Objects

This leaf specializes bounded-below K-injective computation to degree-zero
complexes. It supplies both the bounded-below and unbounded acyclicity forms,
without requiring a global choice of injective resolutions.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

section BoundedBelow

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]

/-- Stacks 05TH: an injective object computes the bounded-below right-derived
functor of every additive functor. -/
@[stacks 05TH]
theorem RightAcyclic.Bounded.of_injective
    (I : 𝒜) [Injective I] :
    RightAcyclic.Bounded F I := by
  let K := (CochainComplex.singleFunctor 𝒜 0).obj I
  letI : ∀ n : ℤ, Injective (K.X n) := fun n ↦
    inferInstanceAs (Injective (((HomologicalComplex.single 𝒜 (up ℤ) (0 : ℤ)).obj I).X n))
  letI : CochainComplex.IsKInjective
      (((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj I).obj.as) := by
    change K.IsKInjective
    exact CochainComplex.isKInjective_of_injective K 0
  exact RightDerived.IdentityDenominator.computesAt
    (KInjective.Bounded.Localization.fullyFaithfulTo
      ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj I))

/-- If the source category has enough injectives, bounded-below right-acyclic objects for an
additive functor admit monomorphic embeddings. -/
@[stacks 05TH]
instance RightAcyclic.Bounded.hasMonoEmbedding [EnoughInjectives 𝒜] :
    ObjectProperty.HasMonoEmbedding (RightAcyclic.Bounded F) where
  exists_mono X := by
    obtain ⟨p⟩ := EnoughInjectives.presentation X
    exact ⟨p.J, RightAcyclic.Bounded.of_injective F p.J, p.f, p.mono⟩

end BoundedBelow

section Unbounded

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]

/-- Stacks 05TH: an injective object computes the unbounded right-derived
functor of every additive functor. -/
@[stacks 05TH]
theorem RightAcyclic.of_injective
    (I : 𝒜) [Injective I] :
    RightAcyclic F I := by
  let K := (CochainComplex.singleFunctor 𝒜 0).obj I
  letI : ∀ n : ℤ, Injective (K.X n) := fun n ↦
    inferInstanceAs (Injective (((HomologicalComplex.single 𝒜 (up ℤ) (0 : ℤ)).obj I).X n))
  letI : K.IsKInjective := CochainComplex.isKInjective_of_injective K 0
  exact RightDerived.IdentityDenominator.computesAt
    (CochainComplex.IsKInjective.fullyFaithfulTo
      (HomotopyCategory.quasiIso 𝒜 (up ℤ)).Q K)

/-- If the source category has enough injectives, right-acyclic objects for an additive functor
admit monomorphic embeddings. -/
instance RightAcyclic.hasMonoEmbedding [EnoughInjectives 𝒜] :
    ObjectProperty.HasMonoEmbedding (RightAcyclic F) where
  exists_mono X := by
    obtain ⟨p⟩ := EnoughInjectives.presentation X
    exact ⟨p.J, RightAcyclic.of_injective F p.J, p.f, p.mono⟩

end Unbounded


end CategoryTheory.Functor
