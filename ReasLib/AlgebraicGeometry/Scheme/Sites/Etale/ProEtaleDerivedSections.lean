module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleDerived
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Composition

/-!
# Comparison of étale and pro-étale derived global sections

Bounded-below derived global sections and abelian sheaf cohomology agree
after inverse image from the small étale site to the small pro-étale site.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})
variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleToProEt X).op.HasLeftKanExtension F]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify (ProEt.topology X) AddCommGrpCat.{u + 1}]

-- The comparison API needs the weak sheafification witness explicitly.  Reuse
-- the supplied sheafification structure instead of asking typeclass search to
-- rediscover its right-adjoint projection.
local instance : HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{u + 1} :=
  HasSheafify.isRightAdjoint

/-- The abelian inverse image is additive by its adjunction with restriction. -/
instance etaleToProEtPullback_additive :
    (etaleToProEtPullback X AddCommGrpCat.{u + 1}).Additive := by
  letI : (etaleToProEtSheaf X AddCommGrpCat.{u + 1}).Additive :=
    { map_add := by
        intro F G f g
        ext U
        rfl }
  exact (etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1}).left_adjoint_additive

variable [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))]
variable [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor (ProEt.topology X) (ProEt.globalProEt X)).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso
      (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}))]

/-- The underived comparison `Γ_et ⟶ ε⁻¹ ⋙ Γ_proet`, obtained from the
sheaf adjunction unit and restriction of sections at the identity object. -/
def etaleToProEt_globalSectionsComparison :
    siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X) ⟶
      etaleToProEtPullback X AddCommGrpCat.{u + 1} ⋙
        siteAbelianSectionsFunctor (ProEt.topology X) (ProEt.globalProEt X) :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight
      (etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1}).unit _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (etaleToProEtPullback X AddCommGrpCat.{u + 1})
      (Functor.isoWhiskerRight
        ((etaleToProEt X).sheafPushforwardContinuousCompSheafToPresheafIso
          AddCommGrpCat.{u + 1} X.smallEtaleTopology (ProEt.topology X))
        ((CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u + 1}).obj
          (op (Etale.globalEtale X)))).hom

attribute [-instance] Functor.sheafPullback_additive in
/-- The homotopy-level comparison into the localized pro-étale derived sections.
Only the exact inverse-image factorization and the right-derived unit are used;
no inverse is selected from the cohomology comparison theorem. -/
def etaleToProEt_globalSectionsComparisonToDerived :
    (siteAbelianSectionsFunctor X.smallEtaleTopology
        (Etale.globalEtale X)).toBoundedBelowDerived ⟶
      DerivedCategory.Plus.Qh ⋙ etaleToProEt_plusPullback X ⋙
        siteAbelianSectionsBoundedBelowDerived
          (ProEt.topology X) (ProEt.globalProEt X) := by
  letI := etaleToProEtPullback_additive X
  exact
    NatTrans.toBoundedBelowDerived (etaleToProEt_globalSectionsComparison X) ≫
      (Functor.toBoundedBelowDerived.compIso
        (etaleToProEtPullback X AddCommGrpCat.{u + 1})
        (siteAbelianSectionsFunctor (ProEt.topology X) (ProEt.globalProEt X))).hom ≫
      Functor.whiskerLeft
        (etaleToProEtPullback X AddCommGrpCat.{u + 1}).mapHomotopyCategoryPlus
        (Functor.RightDerived.Bounded.unit
          (siteAbelianSectionsFunctor (ProEt.topology X) (ProEt.globalProEt X))) ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        (ExactFunctor.Derived.Plus.factorIso
          (ExactFunctor.of (etaleToProEtPullback X AddCommGrpCat.{u + 1}))).hom _ ≫
      (Functor.associator _ _ _).hom

/-- The canonical natural comparison `RΓ_et ⟶ ε⁻¹ ⋙ RΓ_proet`.
It is the universal right-derived extension of the sheaf-level adjunction map. -/
def etaleToProEt_plusPullback_globalSectionsComparison :
    siteAbelianSectionsBoundedBelowDerived X.smallEtaleTopology (Etale.globalEtale X) ⟶
      etaleToProEt_plusPullback X ⋙
        siteAbelianSectionsBoundedBelowDerived
          (ProEt.topology X) (ProEt.globalProEt X) :=
  Functor.rightDerivedDesc _
    (Functor.RightDerived.Bounded.unit
      (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)))
    (HomotopyCategory.Plus.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) _
    (etaleToProEt_globalSectionsComparisonToDerived X)

/-- The canonical comparison is characterized by the right-derived localization unit. -/
theorem etaleToProEt_plusPullback_globalSectionsComparison_fac :
    Functor.RightDerived.Bounded.unit
        (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)) ≫
      Functor.whiskerLeft DerivedCategory.Plus.Qh
        (etaleToProEt_plusPullback_globalSectionsComparison X) =
      etaleToProEt_globalSectionsComparisonToDerived X :=
  Functor.rightDerived_fac _ _ _ _ _

/-- Stacks 099W: the canonical comparison of bounded-below derived global sections
is invertible for every complex of abelian étale sheaves. -/
theorem etaleToProEt_plusPullback_globalSectionsComparison_isIso
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso ((etaleToProEt_plusPullback_globalSectionsComparison X).app K) :=
  sorry

/-- Bounded-below derived global sections of abelian étale sheaves on a scheme
are isomorphic to pro-étale derived global sections of their derived inverse image. -/
theorem etaleToProEt_plusPullback_globalSections_isIsomorphic
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIsomorphic
      ((siteAbelianSectionsBoundedBelowDerived
          X.smallEtaleTopology (Etale.globalEtale X)).obj K)
      ((siteAbelianSectionsBoundedBelowDerived
          (ProEt.topology X) (ProEt.globalProEt X)).obj
        ((etaleToProEt_plusPullback X).obj K)) := by
  exact ⟨@asIso _ _ _ _ _
    (etaleToProEt_plusPullback_globalSectionsComparison_isIso X K)⟩

attribute [-instance] Functor.sheafPullback_additive in
/-- The exact inverse-image action commutes with placing a sheaf in degree zero.
This is transported from the canonical ambient derived-category comparison. -/
def etaleToProEt_plusPullback_singleIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (etaleToProEt_plusPullback X).obj
        ((DerivedCategory.Plus.singleFunctor
          (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (0 : ℤ)).obj F) ≅
      (DerivedCategory.Plus.singleFunctor
        (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}) (0 : ℤ)).obj
          ((etaleToProEtPullback X AddCommGrpCat.{u + 1}).obj F) := by
  letI := etaleToProEtPullback_additive X
  exact
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι).preimageIso
      (((etaleToProEtPullback X AddCommGrpCat.{u + 1}).mapDerivedCategory.mapIso
        ((DerivedCategory.Plus.singleFunctorιIso
          (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).app F)) ≪≫
        ((etaleToProEtPullback X AddCommGrpCat.{u + 1}).mapDerivedCategorySingleFunctor 0).app F ≪≫
        ((DerivedCategory.Plus.singleFunctorιIso
          (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}) 0).app
            ((etaleToProEtPullback X AddCommGrpCat.{u + 1}).obj F)).symm)

/-- The canonical comparison on sheaf cohomology, in every integer degree. -/
def etaleToProEtPullback_cohomologyComparison
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} i).map
    ((etaleToProEt_plusPullback_globalSectionsComparison X).app
      ((DerivedCategory.Plus.singleFunctor
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F) ≫
      (siteAbelianSectionsBoundedBelowDerived
        (ProEt.topology X) (ProEt.globalProEt X)).map
          (etaleToProEt_plusPullback_singleIso X F).hom)

/-- Stacks 099W: the canonical sheaf cohomology comparison is invertible. -/
theorem etaleToProEtPullback_cohomologyComparison_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℤ) :
    IsIso (etaleToProEtPullback_cohomologyComparison X F i) := by
  exact ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} i).mapIso
    ((@asIso _ _ _ _ _ (etaleToProEt_plusPullback_globalSectionsComparison_isIso X
      ((DerivedCategory.Plus.singleFunctor
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F))) ≪≫
      (siteAbelianSectionsBoundedBelowDerived
        (ProEt.topology X) (ProEt.globalProEt X)).mapIso
          (etaleToProEt_plusPullback_singleIso X F))).isIso_hom

/-- In every nonnegative degree, the cohomology of an abelian étale sheaf on a scheme
is isomorphic to the pro-étale cohomology of its inverse-image sheaf. -/
theorem etaleToProEtPullback_cohomology_isIsomorphic
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℕ) :
    IsIsomorphic
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (i : ℤ)).obj
        ((siteAbelianSectionsBoundedBelowDerived
            X.smallEtaleTopology (Etale.globalEtale X)).obj
          ((DerivedCategory.Plus.singleFunctor
              (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (0 : ℤ)).obj F)))
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (i : ℤ)).obj
        ((siteAbelianSectionsBoundedBelowDerived
            (ProEt.topology X) (ProEt.globalProEt X)).obj
          ((DerivedCategory.Plus.singleFunctor
              (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}) (0 : ℤ)).obj
            ((etaleToProEtPullback X AddCommGrpCat.{u + 1}).obj F)))) := by
  letI := etaleToProEtPullback_cohomologyComparison_isIso X F (i : ℤ)
  exact ⟨asIso (etaleToProEtPullback_cohomologyComparison X F (i : ℤ))⟩

end AlgebraicGeometry.Scheme

end

end
