module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable
public import ReasLib.Algebra.Homology.HomotopyCategory.MapIdentity
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universality of Bounded-Below Right Derived Delta Functors

The theorems here are the acyclicity-based universal properties of the
cohomological delta functor supplied by the sibling `DeltaFunctor` leaf.
They are separated from the concrete comparison and connecting-morphism data
so users who only need a degreewise functor do not import the universality
layer.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

/-- The identity-induced functor to the bounded-below derived category is a
localization, via the canonical identity comparison on the homotopy category. -/
instance Functor.toBoundedBelowDerived.isLocalization_id
    (𝒜 : Type u₁) [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜] :
    (𝟭 𝒜).toBoundedBelowDerived.IsLocalization
      (HomotopyCategory.Plus.quasiIso 𝒜) := by
  let e : (𝟭 𝒜).mapHomotopyCategoryPlus ≅ 𝟭 (HomotopyCategory.Plus 𝒜) :=
    ((HomotopyCategory.plus 𝒜).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι 𝒜)
        (Functor.mapHomotopyCategoryIdIso 𝒜))
  exact Functor.IsLocalization.of_iso (HomotopyCategory.Plus.quasiIso 𝒜)
    ((Functor.isoWhiskerRight e DerivedCategory.Plus.Qh) ≪≫
      Functor.leftUnitor DerivedCategory.Plus.Qh).symm

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]
  [RF.CommShift ℤ] [RF.IsTriangulated]

include α hRF

/-- Stacks 05TE: if every object embeds into an object computing the
bounded-below right derived functor of an additive functor, then
the resulting bounded-below cohomological delta functor is universal. -/
@[stacks 05TE]
theorem Functor.RightDerived.Universal.ofAcyclic
    (hacyclic : ∀ X : 𝒜, ∃ (Y : 𝒜) (i : X ⟶ Y), Mono i ∧
      RightAcyclic.Bounded F Y) :
    CohomologicalDeltaFunctor.IsUniversal (Functor.RightDerived.cohomological RF F α) := by
  apply CohomologicalDeltaFunctor.isUniversal_of_effaceable
  intro n hn X
  obtain ⟨Y, i, hi, hY⟩ := hacyclic X
  refine ⟨Y, i, hi, ?_⟩
  change (Functor.RightDerived.degree RF (n : ℤ)).map i = 0
  exact (((Functor.RightAcyclic.Bounded.iff_zero_and_vanishes F RF α Y).mp hY).2
    (i := (n : ℤ)) (by exact_mod_cast hn)).eq_of_tgt _ _

/-- A mono-embedding class of bounded right-acyclic objects supplies the
universality hypothesis without exposing chosen embeddings downstream. -/
@[stacks 05TE "universality from enough bounded right-acyclic objects"]
theorem Functor.RightDerived.Universal.ofHasMonoEmbedding
    [ObjectProperty.HasMonoEmbedding (Functor.RightAcyclic.Bounded F)] :
    CohomologicalDeltaFunctor.IsUniversal
      (Functor.RightDerived.cohomological RF F α) := by
  apply Functor.RightDerived.Universal.ofAcyclic F RF α
  intro X
  obtain ⟨Y, hY, i, hi⟩ :=
    ObjectProperty.HasMonoEmbedding.exists_mono (P := Functor.RightAcyclic.Bounded F) X
  exact ⟨Y, i, hi, hY⟩

end

section Canonical

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]
  [hAcyclic : ObjectProperty.HasMonoEmbedding (Functor.RightAcyclic.Bounded F)]

include hAcyclic

/-- The cohomological delta functor of the canonical bounded-below right
derived model is universal when bounded right-acyclic objects provide mono
embeddings. -/
@[stacks 05TE "universality of the canonical bounded-below right-derived delta functor"]
theorem Functor.RightDerived.Bounded.cohomological_isUniversal :
    CohomologicalDeltaFunctor.IsUniversal
      (Functor.RightDerived.Bounded.cohomological F) :=
  Functor.RightDerived.Universal.ofHasMonoEmbedding F
    (Functor.RightDerived.Bounded.functor F) (Functor.RightDerived.Bounded.unit F)

/-- Universality of the canonical bounded-below right-derived delta functor
is available to typeclass search. -/
@[stacks 05TE "canonical bounded-below right-derived universality instance"]
instance Functor.RightDerived.Bounded.cohomological.isUniversal :
    CohomologicalDeltaFunctor.IsUniversal
      (Functor.RightDerived.Bounded.cohomological F) :=
  Functor.RightDerived.Bounded.cohomological_isUniversal F

end Canonical

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]
  [RF.CommShift ℤ] [RF.IsTriangulated]

include α hRF

/-- The bounded/unbounded acyclicity comparison transports enough unbounded
right-acyclic objects to universality of the bounded-below delta functor.
No degreewise comparison, injective resolutions, or unbounded total derived
functor is required. -/
@[stacks 05TE]
theorem Functor.RightDerived.Universal.ofComparison
    (hacyclic : ∀ X : 𝒜, ∃ (Y : 𝒜) (i : X ⟶ Y), Mono i ∧ RightAcyclic F Y) :
    CohomologicalDeltaFunctor.IsUniversal (Functor.RightDerived.cohomological RF F α) := by
  apply Functor.RightDerived.Universal.ofAcyclic F RF α
  intro X
  obtain ⟨Y, i, hi, hY⟩ := hacyclic X
  exact ⟨Y, i, hi, (Functor.RightAcyclic.iff_boundedBelow F Y).mp hY⟩

end

end CategoryTheory
