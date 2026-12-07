module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology

/-!
# The Picard group as first cohomology of units

This file bundles the canonical Picard cohomology-class map as an additive
equivalence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.PicardGroup

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (A : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasExt.{w} (Sheaf J AddCommGrpCat.{max u v})]
variable [A.IsLocallyRinged]

/-- The inverse sends a cohomology class to its quotient-fiber torsor class, then to the
class of the associated module, with its explicit local-Hom dual. -/
noncomputable def cohomologyInverseFunction [A.IsLocallyRinged] :
    (CategoryTheory.Sheaf.unitsAddSheaf A).H 1 → PicardGroup J A :=
  fun x ↦ associatedClass A
    (CategoryTheory.Sheaf.Torsor.Cohomology.inverseClassMap
      (CategoryTheory.Sheaf.unitsAddSheaf A) x)

/-- The inverse comparison is computed through the quotient-fiber torsor and its associated
module class. -/
theorem cohomologyInverseFunction_apply
    (x : (CategoryTheory.Sheaf.unitsAddSheaf A).H 1) :
    cohomologyInverseFunction A x = associatedClass A
      (CategoryTheory.Sheaf.Torsor.Cohomology.inverseClassMap
        (CategoryTheory.Sheaf.unitsAddSheaf A) x) := rfl

/-- Applying the inverse function after `cohomologyClass` recovers a Picard
class. -/
theorem cohomologyInverseFunction_cohomologyClass (x : PicardGroup J A) :
    cohomologyInverseFunction A (cohomologyClass A x) = x := by
  rw [cohomologyInverseFunction_apply, cohomologyClass_apply,
    CategoryTheory.Sheaf.Torsor.Cohomology.inverseClassMap_classMap,
    associatedClass_generatorTorsorClass]

/-- Applying `cohomologyClass` after its inverse function recovers the
cohomology class. -/
theorem cohomologyClass_cohomologyInverseFunction
    (x : (CategoryTheory.Sheaf.unitsAddSheaf A).H 1) :
    cohomologyClass A (cohomologyInverseFunction A x) = x := by
  rw [cohomologyClass_apply, cohomologyInverseFunction_apply,
    generatorTorsorClass_associatedClass,
    CategoryTheory.Sheaf.Torsor.Cohomology.classMap_inverseClassMap]

/-- The inverse function sends zero to the neutral Picard class. -/
theorem cohomologyInverseFunction_zero : cohomologyInverseFunction A 0 = 0 := by
  apply (cohomologyClass_bijective A).1
  rw [cohomologyClass_cohomologyInverseFunction, map_zero]

/-- The inverse function is additive. -/
theorem cohomologyInverseFunction_add
    (x y : (CategoryTheory.Sheaf.unitsAddSheaf A).H 1) :
    cohomologyInverseFunction A (x + y) =
      cohomologyInverseFunction A x + cohomologyInverseFunction A y := by
  apply (cohomologyClass_bijective A).1
  rw [map_add, cohomologyClass_cohomologyInverseFunction,
    cohomologyClass_cohomologyInverseFunction, cohomologyClass_cohomologyInverseFunction]

/-- The inverse additive homomorphism from first units cohomology to the
Picard group. -/
noncomputable def cohomologyInverse :
    (CategoryTheory.Sheaf.unitsAddSheaf A).H 1 →+ PicardGroup J A where
  toFun := cohomologyInverseFunction A
  map_zero' := cohomologyInverseFunction_zero A
  map_add' := cohomologyInverseFunction_add A

/-- The additive equivalence from the Picard group to first cohomology of the
units sheaf. -/
noncomputable def cohomologyEquiv :
    PicardGroup J A ≃+ (CategoryTheory.Sheaf.unitsAddSheaf A).H 1 where
  toFun := cohomologyClass A
  invFun := cohomologyInverseFunction A
  left_inv := cohomologyInverseFunction_cohomologyClass A
  right_inv := cohomologyClass_cohomologyInverseFunction A
  map_add' := (cohomologyClass A).map_add

/-- Applying the inverse comparison after `cohomologyClass` recovers a
Picard class. -/
theorem cohomologyInverse_cohomologyClass (x : PicardGroup J A) :
    cohomologyInverse A (cohomologyClass A x) = x :=
  cohomologyInverseFunction_cohomologyClass A x

/-- Applying `cohomologyClass` after its inverse recovers the cohomology
class. -/
theorem cohomologyClass_cohomologyInverse
    (x : (CategoryTheory.Sheaf.unitsAddSheaf A).H 1) :
    cohomologyClass A (cohomologyInverse A x) = x :=
  cohomologyClass_cohomologyInverseFunction A x

/-- The forward map of `cohomologyEquiv` is the canonical Picard cohomology
class map. -/
theorem cohomologyEquiv_apply (x : PicardGroup J A) :
    cohomologyEquiv A x = cohomologyClass A x := rfl

end SheafOfModules.RingedSite.PicardGroup
