module

public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction

/-!
# Injective abelian sheaves under fiber restriction
-/

@[expose] public section

open CategoryTheory ComplexShape Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J] (n : SimplexCategory)
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ m, HasSheafify (J m).toGrothendieck AddCommGrpCat.{w}]
variable [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
  (ι F (op n)).op.HasLeftKanExtension P]

/-- Restriction to any component of a fiberwise simplicial site preserves injective
abelian sheaves. -/
instance fiberRestrict_preservesInjectiveObjects :
    (fiberRestrict F J AddCommGrpCat.{w} n).PreservesInjectiveObjects :=
  by
    letI : CategoryTheory.Limits.PreservesFiniteLimits
        (fiberAbelianLowerShriek F J n) := (fiberAbelianLowerShriek_exact F J n).1
    exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (fiberAbelianLowerShriek_adjunction F J n)

/-- Termwise restriction to any component of a fiberwise simplicial site preserves
K-injective cochain complexes of abelian sheaves. -/
instance fiberRestrict_isKInjective
    (I : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((fiberRestrict F J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)).obj I) :=
  CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    (fiberAbelianLowerShriek_adjunction F J n) (fiberAbelianLowerShriek_exact F J n)

end CategoryTheory.Grothendieck
