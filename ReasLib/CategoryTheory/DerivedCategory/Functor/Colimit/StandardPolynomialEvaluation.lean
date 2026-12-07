module

public import ReasLib.Algebra.PolynomialSite.StandardResolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.PolynomialEvaluation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower shriek on the standard polynomial resolution

Derived lower shriek on the opposite polynomial site `C_{B/A}` is computed by
evaluation on the standard simplicial resolution of `B` over `A`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SSet.modelCategoryQuillen
open scoped CategoryTheory

universe u q q'

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

section AbelianGroups

variable [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})]

/-- The specified standard-resolution comparison, from evaluation to derived lower shriek. -/
noncomputable def lowerShriek_standard_eval_abelian_comparison :
    CosimplicialObject.Evaluation.toDerived AddCommGrpCat.{u}
        (standardCosimplicial A B) ⟶
      (DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})
          (0 : ℤ)) ⋙ Lπ![(PolynomialSite A B), AddCommGrpCat.{u}] :=
  lowerShriek_eval_abelian_comparison (standardHom A B)
    (standard_isPolynomial A B) (standardHom_rlp A B)

/-- The standard-resolution comparison is invertible. -/
theorem lowerShriek_standard_eval_abelian_comparison_isIso :
    IsIso (lowerShriek_standard_eval_abelian_comparison A B) := by
  exact lowerShriek_eval_abelian_comparison_isIso (standardHom A B)
    (standard_isPolynomial A B) (standardHom_rlp A B)

/-- Derived lower shriek of abelian-group presheaves on the opposite polynomial site
is naturally isomorphic to evaluation on the standard polynomial resolution. -/
@[stacks 08PT]
theorem lowerShriek_standard_eval_abelian :
    IsIsomorphic
      ((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u}) (0 : ℤ)) ⋙
        Lπ![(PolynomialSite A B), AddCommGrpCat.{u}])
      (CosimplicialObject.Evaluation.toDerived AddCommGrpCat.{u}
        (standardCosimplicial A B)) := by
  letI := lowerShriek_standard_eval_abelian_comparison_isIso A B
  exact ⟨(asIso (lowerShriek_standard_eval_abelian_comparison A B)).symm⟩

/-- Derived lower shriek of an abelian-group presheaf is isomorphic in `D(Ab)` to
its evaluation on the standard polynomial resolution. -/
theorem lowerShriek_standard_eval_abelian_obj
    (F : (PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsIsomorphic
      (((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u}) (0 : ℤ)) ⋙
          Lπ![(PolynomialSite A B), AddCommGrpCat.{u}]).obj F)
      ((CosimplicialObject.Evaluation.toDerived AddCommGrpCat.{u}
          (standardCosimplicial A B)).obj F) := by
  obtain ⟨e⟩ := lowerShriek_standard_eval_abelian A B
  exact ⟨e.app F⟩

end AbelianGroups

section Modules

variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

/-- The specified standard-resolution module comparison, from evaluation to derived lower shriek. -/
noncomputable def lowerShriek_standard_eval_module_comparison :
    CosimplicialObject.Evaluation.toDerived (ModuleCat.{u} B)
        (standardCosimplicial A B) ⟶
      (DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
          (0 : ℤ)) ⋙ Lπ![(PolynomialSite A B), (ModuleCat.{u} B)] :=
  lowerShriek_eval_module_comparison (standardHom A B)
    (standard_isPolynomial A B) (standardHom_rlp A B)

/-- The standard-resolution module comparison is invertible. -/
theorem lowerShriek_standard_eval_module_comparison_isIso :
    IsIso (lowerShriek_standard_eval_module_comparison A B) := by
  exact lowerShriek_eval_module_comparison_isIso (standardHom A B)
    (standard_isPolynomial A B) (standardHom_rlp A B)

/-- Derived lower shriek of presheaves of `B`-modules on the opposite polynomial
site is naturally isomorphic to evaluation on the standard polynomial resolution. -/
@[stacks 08PT]
theorem lowerShriek_standard_eval_module :
    IsIsomorphic
      ((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)) ⋙
        Lπ![(PolynomialSite A B), (ModuleCat.{u} B)])
      (CosimplicialObject.Evaluation.toDerived (ModuleCat.{u} B)
        (standardCosimplicial A B)) := by
  letI := lowerShriek_standard_eval_module_comparison_isIso A B
  exact ⟨(asIso (lowerShriek_standard_eval_module_comparison A B)).symm⟩

/-- Derived lower shriek of a presheaf of `B`-modules is isomorphic in `D(B)` to
its evaluation on the standard polynomial resolution. -/
theorem lowerShriek_standard_eval_module_obj
    (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    IsIsomorphic
      (((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)) ⋙
          Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).obj F)
      ((CosimplicialObject.Evaluation.toDerived (ModuleCat.{u} B)
          (standardCosimplicial A B)).obj F) := by
  obtain ⟨e⟩ := lowerShriek_standard_eval_module A B
  exact ⟨e.app F⟩

end Modules

end Algebra.PolynomialSite
