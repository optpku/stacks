module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded.Global
public import ReasLib.CategoryTheory.Sites.Cech.DeltaFunctor
public import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-functor comparisons for Cech cohomology

This leaf owns the source-specific comparison between Cech cohomology and the ordinary right
derived functors of its degree-zero branch. The generic injective-resolution computation remains
owned by `InjectiveResolution.isoRightDerivedObj`; universality criteria live in the independent
`Cech.Universal` leaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A] [AB4StarOfSize.{w} A]
variable [HasInjectiveResolutions (Cᵒᵖ ⥤ A)]

/-- Positive Čech cohomology is naturally isomorphic to the corresponding ordinary right
derived functor of degree-zero Čech cohomology. -/
@[stacks 03AU "Cech cohomology as a right derived functor"]
theorem cohomologyFunctor_isIsomorphic_rightDerived (p : ℕ) :
    IsIsomorphic ((cohomologyFunctor (A := A) U family (p + 1)).obj)
      (((cohomologyFunctor (A := A) U family 0).obj).rightDerived (p + 1)) := sorry

/-- The Čech complex of a presheaf admits a quasi-isomorphism to the complex obtained by
applying degree-zero Čech cohomology to an injective resolution. -/
@[stacks 03AU "Cech complex comparison with an injective resolution"]
theorem complex_quasiIso_to_cohomologyZero
    (F : Cᵒᵖ ⥤ A) (I : InjectiveResolution F) :
    ∃ φ : (cechComplexOnPresheaves U family).obj F ⟶
        (((cohomologyFunctor (A := A) U family 0).obj.mapHomologicalComplex (up ℕ)).obj
          I.cocomplex),
      QuasiIso φ := sorry

end CategoryTheory.Cech

namespace CategoryTheory.Cech.FixedTarget

open CategoryTheory CategoryTheory.Limits
open ComplexShape

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

attribute [local instance] HasDerivedCategory.standard

/- A single δ-functor isomorphism records the compatibility with all Čech
  connecting maps.  Its degree-zero component is normalized by the canonical
  comparison to the ordinary right-derived functor. -/
@[stacks 03AU "fixed-target Cech cohomology as a canonical delta-functor right-derived functor"]
theorem cohomologyFunctor_deltaFunctorIso_rightDerived
    [HasInjectiveResolutions
      (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Functor.RightDerived.EverywhereDefined
      (cohomologyFunctor family 0).obj.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}))] :
    ∃! e : CohomologicalDeltaFunctor.HomIso (deltaFunctor family)
        (Functor.RightDerived.Bounded.cohomologicalOfEverywhereDefined
          (cohomologyFunctor family 0).obj),
      e.hom.app 0 ≫
          (Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
            (cohomologyFunctor family 0).obj 0).hom =
        eqToHom (deltaFunctor_obj family 0) ≫
          (cohomologyFunctor family 0).obj.toRightDerivedZero := by
  sorry

/-- Fixed-target Čech cohomology is naturally isomorphic in every nonnegative degree to the
right derived functor of its degree-zero branch. -/
@[stacks 03AU "fixed-target Cech cohomology as a right derived functor"]
theorem cohomologyFunctor_isIsomorphic_rightDerived (p : ℕ) :
    IsIsomorphic ((cohomologyFunctor family p).obj)
      (((cohomologyFunctor family 0).obj).rightDerived p) := by
  letI := Functor.KInjective.Bounded.everywhereDefinedOfEnoughInjectives
    (cohomologyFunctor family 0).obj.toBoundedBelowDerived
  obtain ⟨e, _⟩ := cohomologyFunctor_deltaFunctorIso_rightDerived family
  let ep : ((deltaFunctor family).F p).obj ≅
      (Functor.RightDerived.Bounded.cohomologicalOfEverywhereDefined
        (cohomologyFunctor family 0).obj).F p |>.obj :=
    { hom := e.hom.app p
      inv := e.inv.app p
      hom_inv_id := by
        simpa only [CohomologicalDeltaFunctor.comp_app,
          CohomologicalDeltaFunctor.id_app] using
          congrArg (fun t => t.app p) e.hom_inv_id
      inv_hom_id := by
        simpa only [CohomologicalDeltaFunctor.comp_app,
          CohomologicalDeltaFunctor.id_app] using
          congrArg (fun t => t.app p) e.inv_hom_id }
  exact ⟨eqToIso (deltaFunctor_obj family p).symm ≪≫ ep ≪≫
    (Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
      (cohomologyFunctor family 0).obj p)⟩

/-- The fixed-target Čech complex compares to degree-zero Čech cohomology applied to an
injective resolution. -/
@[stacks 03AU "fixed-target Cech complex comparison with an injective resolution"]
theorem complex_quasiIso_to_cohomologyZero
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (I : InjectiveResolution F) :
    ∃ φ : (cochainFunctor family).obj F ⟶
        (((cohomologyFunctor family 0).obj.mapHomologicalComplex (up ℕ)).obj
          I.cocomplex),
      QuasiIso φ := sorry

end CategoryTheory.Cech.FixedTarget
