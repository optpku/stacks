module

public import ReasLib.RingTheory.CotangentComplex.Basic
public import ReasLib.Algebra.PolynomialSite.Differentials
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.StandardPolynomialEvaluation
public import ReasLib.Algebra.PolynomialSite.ChangeOfRings
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent complexes and the polynomial site

The cotangent complex is computed by derived lower shriek of the presheaf of
scalar-extended Kähler differentials on the opposite polynomial site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra
open Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial.Site
open scoped CategoryTheory

universe u q q'

namespace Algebra.CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The two presentations of the scalar-extended differentials on the standard resolution
have the same simplicial operators. -/
theorem standardOmegaSimplicial_map
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (CommRingCat.Under.CotangentComplex.simplicialModule (CommRingCat.of A)
        ((CommRingCat.of A).mkUnder B)).map f =
      ((CosimplicialObject.Evaluation.simplicial (ModuleCat.{u} B)
        (standardCosimplicial A B)).obj (omegaSheaf A B)).map f := by
  sorry

/-- The canonical identification of the shared cotangent simplicial module with evaluation
of `omegaSheaf` on the standard resolution. Both component maps are identities on the same
scalar-extended differential module; no isomorphism is selected from an existence theorem. -/
noncomputable def standardOmegaSimplicialIso :
    CommRingCat.Under.CotangentComplex.simplicialModule (CommRingCat.of A)
        ((CommRingCat.of A).mkUnder B) ≅
      (CosimplicialObject.Evaluation.simplicial (ModuleCat.{u} B)
        (standardCosimplicial A B)).obj (omegaSheaf A B) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    exact (Category.comp_id _).trans
      ((standardOmegaSimplicial_map A B f).trans (Category.id_comp _).symm))

/-- The forward standard-resolution comparison is the identity in each simplicial degree. -/
@[simp] theorem standardOmegaSimplicialIso_hom_app (n : SimplexCategoryᵒᵖ) :
    (standardOmegaSimplicialIso A B).hom.app n = 𝟙 _ := rfl

/-- The inverse standard-resolution comparison is also the identity in each degree. -/
@[simp] theorem standardOmegaSimplicialIso_inv_app (n : SimplexCategoryᵒᵖ) :
    (standardOmegaSimplicialIso A B).inv.app n = 𝟙 _ := rfl

/-- The canonical chain-level identification used in the standard-resolution proof of 08PU. -/
noncomputable def standardOmegaComplexIso :
    Algebra.cotangentComplex A B ≅
      ((CosimplicialObject.Evaluation.complex (ModuleCat.{u} B)
        (standardCosimplicial A B)) ⋙
          ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).obj
        (omegaSheaf A B) :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} B) ⋙
      ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).mapIso
    (standardOmegaSimplicialIso A B)

/-- The canonical derived identification with standard evaluation. This is the explicit
cotangent-complex leg of 08PU; the comparison from standard evaluation to derived lower shriek
is a separate construction. -/
noncomputable def standardOmegaDerivedIso [HasDerivedCategory.{q'} (ModuleCat.{u} B)] :
    DerivedCategory.Q.obj (Algebra.cotangentComplex A B) ≅
      (CosimplicialObject.Evaluation.toDerived (ModuleCat.{u} B)
        (standardCosimplicial A B)).obj (omegaSheaf A B) :=
  DerivedCategory.Q.mapIso (standardOmegaComplexIso A B)

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived (PolynomialSite A B) (ModuleCat.{u} B))
  (HomotopyCategory.quasiIso ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
    (ComplexShape.up ℤ))]

/-- The standard-resolution specialization of the canonical evaluation-to-derived-colimit
comparison. The inverse here is the fixed direction of the concrete natural isomorphism,
not an isomorphism selected from `IsIsomorphic`. -/
noncomputable def standardEvaluationToDerivedColimit :
    CosimplicialObject.Evaluation.toDerived (ModuleCat.{u} B) (standardCosimplicial A B) ⟶
      DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ) ⋙
        Lπ![(PolynomialSite A B), (ModuleCat.{u} B)] :=
  (CategoryTheory.DerivedColimit.singleDerivedColimitIsoEvaluation
    (ModuleCat.{u} B) (standardCosimplicial A B)
    (asCosimplicial_hasHomSpaces (standardHom A B) (standard_isPolynomial A B)
      (standardHom_rlp A B))).inv

/-- The specified canonical comparison of 08PU, from the cotangent complex to derived
lower shriek of the scalar-extended differentials in degree zero. -/
noncomputable def lowerShriekOmegaComparison :
    DerivedCategory.Q.obj (Algebra.cotangentComplex A B) ⟶
      (Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).obj
        ((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
          (0 : ℤ)).obj (omegaSheaf A B)) :=
  (standardOmegaDerivedIso A B).hom ≫
    (standardEvaluationToDerivedColimit A B).app (omegaSheaf A B)

/-- The two specified comparison factors are invertible. -/
theorem lowerShriekOmegaComparison_isIso : IsIso (lowerShriekOmegaComparison A B) := by
  have h₁ : IsIso (standardOmegaDerivedIso A B).hom :=
    (standardOmegaDerivedIso A B).isIso_hom
  have h₂ : IsIso ((standardEvaluationToDerivedColimit A B).app (omegaSheaf A B)) := by
    unfold standardEvaluationToDerivedColimit
    infer_instance
  change IsIso ((standardOmegaDerivedIso A B).hom ≫
    (standardEvaluationToDerivedColimit A B).app (omegaSheaf A B))
  exact @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- The cotangent complex of an algebra is canonically isomorphic in its derived category
to derived lower shriek of the presheaf of scalar-extended Kähler differentials, placed
in degree zero, on the opposite polynomial site. -/
@[stacks 08PU]
theorem lowerShriek_omega :
    IsIsomorphic
      (DerivedCategory.Q.obj (Algebra.cotangentComplex A B))
      ((Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).obj
        ((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
            (0 : ℤ)).obj (omegaSheaf A B))) := by
  letI := lowerShriekOmegaComparison_isIso A B
  exact ⟨asIso (lowerShriekOmegaComparison A B)⟩

end Algebra.CotangentComplex

namespace Algebra.CotangentComplex

-- This corollary connects to the standard module-derived presentation used by the
-- lifted ringed site; the preceding 08PU theorem retains its arbitrary localization model.
attribute [local instance] HasDerivedCategory.standard

/-- The 08PU cotangent-complex identification after lifting its small coefficients to
the additive universe of 08QJ. This uses the actual sectionwise lift of `omegaSheaf`. -/
theorem lowerShriek_omega_lift
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u + 1}]
    [Functor.HasLeftDerivedFunctor
      (categoryOverPointColimitToDerived (PolynomialSite A B) AddCommGrpCat.{u + 1})
      (HomotopyCategory.quasiIso
        ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
    [Functor.HasLeftDerivedFunctor
      (categoryOverPointColimitToDerived (PolynomialSite A B) (ModuleCat.{u} B))
      (HomotopyCategory.quasiIso
        ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (ComplexShape.up ℤ))] :
    IsIsomorphic
      ((ModuleCat.forgetDerived B ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}.mapDerivedCategory).obj
          (DerivedCategory.Q.obj (Algebra.cotangentComplex A B)))
      ((lowerShriekConstant A B).obj
        ((DerivedCategory.singleFunctor
          (RingedSite.ModuleCat.{u + 1} (constantRingedSite A B)) (0 : ℤ)).obj
            (liftConstantModule A B (omegaSheaf A B)))) := by
  obtain ⟨e⟩ := lowerShriekConstant_lift A B
  obtain ⟨eΩ⟩ := lowerShriek_omega A B
  exact ⟨((ModuleCat.forgetDerived B ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}.mapDerivedCategory).mapIso eΩ).trans
      (e.app (omegaSheaf A B)).symm⟩

end Algebra.CotangentComplex
