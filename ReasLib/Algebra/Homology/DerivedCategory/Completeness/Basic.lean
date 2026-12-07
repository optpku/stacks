module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.ObjectProperty.Reflector
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness predicates and reflector interface

This file owns the derived completeness predicate for an ideal in the derived category of modules.
It is formulated through vanishing of morphisms after restriction of scalars to localizations away
from elements of the ideal.

@stack 0G3E
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace DerivedCategory

section

variable {A : Type u} [CommRing A]

/-- Every morphism from a derived module over `A_f` to `K` becomes zero after restriction of
scalars along `A → A_f`. -/
@[stacks 091P "localization-away derived-Hom vanishing"]
def localizationAwayDerivedHomVanishingCondition
    (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  ∀ E : DerivedCategory (ModuleCat (Localization.Away f)),
    Subsingleton
      (((ModuleCat.restrictScalars (algebraMap A (Localization.Away f))).mapDerivedCategory.obj E) ⟶
        K)

/-- The source-facing `T(K, f) = 0` condition for the multiplication-by-`f` tower.  This uses
the presentation-independent homotopy-limit predicate, so it does not require a monoidal
structure or a chosen product/limit. -/
@[stacks 091P "localization-away derived T vanishing"]
def localizationAwayTVanishingCondition
    (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  ∃ T : DerivedCategory (ModuleCat A),
    CategoryTheory.HomotopyLimit.IsOf
      (Functor.ofOpSequence (X := fun _ ↦ K) (fun _ ↦ f • 𝟙 K)) T ∧
      CategoryTheory.Limits.IsZero T

/-- The 091P orthogonality condition is equivalent to vanishing of a homotopy-limit
representative of the multiplication-by-`f` tower. -/
@[stacks 091P "orthogonality and derived T vanishing"]
theorem localizationAwayDerivedHomVanishingCondition_iff_localizationAwayTVanishingCondition
    (f : A) (K : DerivedCategory (ModuleCat A)) :
    localizationAwayDerivedHomVanishingCondition f K ↔
      localizationAwayTVanishingCondition f K := sorry

/-- A derived `A`-module is derived complete with respect to an ideal `I` when the
localization-away vanishing condition holds for every element of `I`. -/
@[stacks 091S "(1), derived-complete complex"]
def IsDerivedCompleteWithRespectTo
    (K : DerivedCategory (ModuleCat A)) (I : Ideal A) : Prop :=
  ∀ f ∈ I, localizationAwayDerivedHomVanishingCondition f K

/-- Derived completeness with respect to `I` is exactly the family of localization-away
vanishing conditions indexed by elements of `I`. -/
theorem isDerivedCompleteWithRespectTo_iff
    (K : DerivedCategory (ModuleCat A)) (I : Ideal A) :
    K.IsDerivedCompleteWithRespectTo I ↔
      ∀ f ∈ I, localizationAwayDerivedHomVanishingCondition f K := Iff.rfl

/-- Derived completeness with respect to `I` is equivalently the source's vanishing condition
for the multiplication-by-`f` tower for every `f ∈ I`. -/
@[stacks 091S "derived-complete T criterion"]
theorem isDerivedCompleteWithRespectTo_iff_localizationAwayTVanishingCondition
    (K : DerivedCategory (ModuleCat A)) (I : Ideal A) :
    K.IsDerivedCompleteWithRespectTo I ↔
      ∀ f ∈ I, localizationAwayTVanishingCondition f K := by
  constructor
  · intro h f hf
    exact (localizationAwayDerivedHomVanishingCondition_iff_localizationAwayTVanishingCondition
      f K).mp (h f hf)
  · intro h f hf
    exact (localizationAwayDerivedHomVanishingCondition_iff_localizationAwayTVanishingCondition
      f K).mpr (h f hf)

/-- The object property on `DerivedCategory (ModuleCat A)` selecting complexes derived complete
with respect to `I`. -/
@[stacks 091S "derived-complete object property"]
abbrev derivedCompleteObjectProperty (I : Ideal A) :
    ObjectProperty (DerivedCategory (ModuleCat A)) :=
  fun K ↦ K.IsDerivedCompleteWithRespectTo I

namespace DerivedCompletion

variable {I : Ideal A}

/-- A chosen reflector from the derived category of `A`-modules to the full subcategory of
objects derived complete with respect to `I`. -/
@[stacks 0G3E "derived-completion reflector"]
abbrev Reflector (I : Ideal A) :=
  ObjectProperty.Reflector (derivedCompleteObjectProperty I)

namespace Reflector

/-- The derived-completion endofunctor induced by a chosen reflector. -/
@[stacks 0G3E "derived-completion endofunctor"]
def completion (R : Reflector I) :
    DerivedCategory (ModuleCat A) ⥤ DerivedCategory (ModuleCat A) :=
  ObjectProperty.Reflector.reflection R

/-- The derived completion of an object under a chosen reflector. -/
@[stacks 0G3E "derived-completion object"]
def obj (R : Reflector I) (K : DerivedCategory (ModuleCat A)) :
    DerivedCategory (ModuleCat A) :=
  R.completion.obj K

/-- The `n`-th cohomology module of the derived completion of `K`. -/
@[stacks 0G3E "cohomology of a derived completion"]
def cohomology (R : Reflector I) (n : ℤ) (K : DerivedCategory (ModuleCat A)) :
    ModuleCat A :=
  (homologyFunctor (ModuleCat A) n).obj (R.obj K)

/-- The universal map from an object to its derived completion. -/
@[stacks 0G3E "derived-completion unit"]
def unit (R : Reflector I) :
    𝟭 (DerivedCategory (ModuleCat A)) ⟶ R.completion :=
  ObjectProperty.Reflector.unit R

/-- The universal lift from the reflection of `K` to a derived-complete target `L`. -/
@[stacks 0G3E "derived-completion universal lift"]
def lift (R : Reflector I) {K L : DerivedCategory (ModuleCat A)}
    (hL : L.IsDerivedCompleteWithRespectTo I) (f : K ⟶ L) :
    R.obj K ⟶ L :=
  ((R.adjunction.homEquiv K ⟨L, hL⟩).symm f).hom

/-- The completion unit followed by its universal lift is the original morphism. -/
@[stacks 0G3E "derived-completion universal lift specification"]
theorem unit_comp_lift (R : Reflector I) {K L : DerivedCategory (ModuleCat A)}
    (hL : L.IsDerivedCompleteWithRespectTo I) (f : K ⟶ L) :
    R.unit.app K ≫ R.lift hL f = f := by
  exact (R.adjunction.homEquiv K ⟨L, hL⟩).apply_symm_apply f

/-- A reflector takes every object to one derived complete with respect to its ideal. -/
theorem isDerivedComplete (R : Reflector I) (K : DerivedCategory (ModuleCat A)) :
    (R.obj K).IsDerivedCompleteWithRespectTo I :=
  (R.toFullSubcategory.obj K).property

/-- The canonical comparison between the completion endofunctors induced by two reflectors onto
the same full subcategory. -/
@[stacks 0G3E "uniqueness of the derived-completion endofunctor"]
noncomputable def completionIso (R S : Reflector I) :
    R.completion ≅ S.completion :=
  Functor.isoWhiskerRight (R.adjunction.leftAdjointUniq S.adjunction)
    (derivedCompleteObjectProperty I).ι

/-- The canonical comparison of two reflectors identifies their universal completion maps. -/
@[stacks 0G3E "uniqueness of the derived-completion unit"]
theorem unit_comp_completionIso_hom (R S : Reflector I) :
    R.unit ≫ (R.completionIso S).hom = S.unit := sorry

end Reflector

end DerivedCompletion

end

end DerivedCategory

namespace ModuleCat

section

variable {A : Type u} [CommRing A]

/-- An `A`-module is derived complete with respect to `I` when its degree-zero derived object is
derived complete with respect to `I`. -/
@[stacks 091S "(2), derived-complete module"]
abbrev IsDerivedCompleteWithRespectTo
    (M : ModuleCat.{max u v, u} A) (I : Ideal A) : Prop :=
  _root_.DerivedCategory.IsDerivedCompleteWithRespectTo
    ((DerivedCategory.singleFunctor (ModuleCat.{max u v, u} A) (0 : ℤ)).obj M) I

/-- The object property on `ModuleCat A` selecting modules derived complete with respect to `I`.
-/
@[stacks 091S "derived-complete module object property"]
abbrev derivedCompleteObjectProperty (I : Ideal A) :
    ObjectProperty (ModuleCat.{max u v, u} A) :=
  fun M ↦ M.IsDerivedCompleteWithRespectTo I

end

end ModuleCat
