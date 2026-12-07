module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.Chaotic
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Approximation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived modules on a category with the chaotic topology

This leaf owns the canonical section and restriction functors used to specialize the
comparison-defined quasi-coherent subcategory to a sheaf of rings on the chaotic site.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open SheafOfModules.RingedSite

universe u v w

namespace CategoryTheory.ModulesOnCategory

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

/-- Sections at `U` for modules over a sheaf of rings on the chaotic site. -/
@[stacks 0GYV "chaotic-site sections"]
abbrev chaoticSections (U : C) :
    ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪 ⥤
      ModuleCat.{max (max u v) w} (𝒪.1.obj (op U)) :=
  SheafOfModules.evaluation (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) (op U)

/-- Evaluation at `U` on the chaotic site, bundled as an exact functor. -/
@[stacks 0GYV "exact chaotic-site sections"]
noncomputable def chaoticSectionsExact (U : C) :
    ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪 ⥤ₑ
      ModuleCat.{max (max u v) w} (𝒪.1.obj (op U)) :=
  ⟨SheafOfModules.RingedSite.BaseChange.evaluation 𝒪 U,
    SheafOfModules.RingedSite.Chaotic.BaseChange.evaluation_exact 𝒪 U⟩

section Derived

/-- The canonical derived sections functor at `U` on the chaotic site. Since evaluation is
exact, the direct `mapDerivedCategory` presentation is the primary owner. -/
@[stacks 0GYV "chaotic-site derived sections"]
noncomputable abbrev chaoticRGamma (U : C) :
    RingedSite.Hom.ModuleDerived.{max (max u v) w}
        (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪) ⥤
      DerivedCategory (ModuleCat.{max (max u v) w} (𝒪.1.obj (op U))) :=
  @Functor.mapDerivedCategory
    (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪) inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
    _ inferInstance inferInstance inferInstance
    (chaoticSectionsExact 𝒪 U).obj inferInstance inferInstance inferInstance

/-- The total-right-derived presentation of exact chaotic-site evaluation. -/
@[stacks 0GYV "homotopy total-right-derived chaotic sections"]
noncomputable abbrev chaoticRGammaHomotopy (U : C) :
    RingedSite.Hom.ModuleDerived.{max (max u v) w}
        (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪) ⥤
      DerivedCategory (ModuleCat.{max (max u v) w} (𝒪.1.obj (op U))) :=
  @Functor.RightDerived.Homotopy.functor
    (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪) inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
    _ inferInstance inferInstance inferInstance
    (chaoticSectionsExact 𝒪 U).obj inferInstance inferInstance

/-- Exact and total-right-derived presentations of chaotic-site evaluation are canonically
isomorphic. -/
@[stacks 0GYV "derived sections presentation comparison"]
noncomputable def chaoticRGammaIso (U : C) :
    chaoticRGamma 𝒪 U ≅ chaoticRGammaHomotopy 𝒪 U :=
  @Functor.RightDerived.Exact.homotopyIso
    (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪) inferInstance inferInstance
    _ inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
    inferInstance (chaoticSectionsExact 𝒪 U).obj inferInstance inferInstance inferInstance

/-- For `f : U ⟶ V`, derived restriction on the chaotic site is extension of scalars along
`𝒪(V) ⟶ 𝒪(U)`. -/
@[stacks 0GYV "chaotic-site derived restriction"]
abbrev chaoticDerivedRestrict {U V : C} (f : U ⟶ V) :
    DerivedCategory (ModuleCat.{max (max u v) w} (𝒪.1.obj (op V))) ⥤
      DerivedCategory (ModuleCat.{max (max u v) w} (𝒪.1.obj (op U))) :=
  ModuleCat.derivedExtensionOfScalars ((𝒪.1.map f.op).hom)

/-- The canonical derived base-change map
`RΓ(V, K) ⊗ᴸ[𝒪(V)] 𝒪(U) ⟶ RΓ(U, K)` associated to `f : U ⟶ V`. -/
@[stacks 0GYV "canonical derived base-change comparison"]
noncomputable def chaoticComparison {U V : C} (f : U ⟶ V) :
    chaoticRGamma 𝒪 V ⋙ chaoticDerivedRestrict 𝒪 f ⟶ chaoticRGamma 𝒪 U :=
  @Functor.LeftDerived.Homotopy.Composition.ExactFirst.comparison
    (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪) inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
    (ModuleCat.{max (max u v) w} (𝒪.1.obj (op V))) inferInstance inferInstance inferInstance
    (ModuleCat.{max (max u v) w} (𝒪.1.obj (op U))) inferInstance inferInstance inferInstance
    (chaoticSectionsExact 𝒪 V) (ModuleCat.extendScalars ((𝒪.1.map f.op).hom))
    (chaoticSectionsExact 𝒪 U) inferInstance inferInstance
    (SheafOfModules.RingedSite.BaseChange.natTrans 𝒪 f)

/-- The canonical chaotic-site derived base-change comparison is obtained by descending its
explicit homotopy-level comparison. -/
@[stacks 0GYV "canonical derived base-change localization equation"]
theorem chaoticComparison_fac {U V : C} (f : U ⟶ V) :
    Functor.whiskerLeft
        (RingedSite.Hom.moduleLocalization.{max (max u v) w}
          (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
        (chaoticComparison 𝒪 f) =
      @Functor.LeftDerived.Homotopy.Composition.ExactFirst.comparisonOnHomotopy
        (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
          (⊥ : GrothendieckTopology C) 𝒪) inferInstance inferInstance
        (RingedSite.Hom.moduleCat_hasDerivedCategory
          (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
        (ModuleCat.{max (max u v) w} (𝒪.1.obj (op V))) inferInstance inferInstance inferInstance
        (ModuleCat.{max (max u v) w} (𝒪.1.obj (op U))) inferInstance inferInstance inferInstance
        (chaoticSectionsExact 𝒪 V) (ModuleCat.extendScalars ((𝒪.1.map f.op).hom))
        (chaoticSectionsExact 𝒪 U) inferInstance inferInstance
        (SheafOfModules.RingedSite.BaseChange.natTrans 𝒪 f) := by
  apply Functor.LeftDerived.Homotopy.Composition.ExactFirst.comparison_fac

/-- Restriction of a complex of module sheaves, retaining the actual section maps.
This is the cochain arrow to which the single-arrow approximation applies. -/
def chaoticRestrictionComplex {U V : C} (f : U ⟶ V)
    (K : CochainComplex
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) ℤ) :
    ((chaoticSectionsExact 𝒪 V).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      (ModuleCat.DerivedExtension.restrictionComplex ((𝒪.val.map f.op).hom)).obj
        (((chaoticSectionsExact 𝒪 U).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  f i := (K.X i).val.map f.op
  comm' i j _ := (K.d i j).val.naturality f.op

/-- Restriction in degree `i` is the original restriction of sections. -/
@[simp]
theorem chaoticRestrictionComplex_f {U V : C} (f : U ⟶ V)
    (K : CochainComplex
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) ℤ) (i : ℤ) :
    (chaoticRestrictionComplex 𝒪 f K).f i = (K.X i).val.map f.op := rfl

/-- The ordinary tensor transpose of cochain restriction is the specified section
base-change transformation, with the canonical composition identification. -/
theorem chaoticRestrictionComplex_transpose {U V : C} (f : U ⟶ V)
    (K : CochainComplex
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) ℤ) :
    ((Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj ((𝒪.val.map f.op).hom))
        (ComplexShape.up ℤ)).homEquiv _ _).symm (chaoticRestrictionComplex 𝒪 f K) =
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((chaoticSectionsExact 𝒪 V).obj ⋙
          ModuleCat.extendScalars ((𝒪.val.map f.op).hom)))
        (ComplexShape.up ℤ)).hom.app K ≫
      (NatTrans.mapHomologicalComplex (SheafOfModules.RingedSite.BaseChange.natTrans.{u, v, max (max u v) w, 0} 𝒪 f)
        (ComplexShape.up ℤ)).app K := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((ModuleCat.extendRestrictScalarsAdj ((𝒪.val.map f.op).hom)).homEquiv _ _).symm
    ((K.X i).val.map f.op) =
      𝟙 _ ≫ SheafOfModules.RingedSite.BaseChange.map 𝒪 (K.X i) f
  rw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On any cochain representative, the chaotic derived comparison is the single-arrow
comparison conjugated by the canonical evaluation/localization isomorphisms. -/
theorem chaoticComparison_app_Q {U V : C} (f : U ⟶ V)
    (K : CochainComplex
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) ℤ) :
    (chaoticComparison 𝒪 f).app (DerivedCategory.Q.obj K) =
      (chaoticDerivedRestrict 𝒪 f).map
        ((chaoticSectionsExact 𝒪 V).obj.mapDerivedCategoryFactors.hom.app K) ≫
      ModuleCat.DerivedExtension.comparison ((𝒪.val.map f.op).hom)
        (chaoticRestrictionComplex 𝒪 f K) ≫
      (chaoticSectionsExact 𝒪 U).obj.mapDerivedCategoryFactors.inv.app K := by
  change (chaoticComparison 𝒪 f).app
    (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) = _
  rw [ModuleCat.DerivedExtension.comparison, chaoticRestrictionComplex_transpose,
    Functor.map_comp]
  simp [chaoticComparison,
    Functor.LeftDerived.Homotopy.Composition.ExactFirst.comparison,
    Functor.LeftDerived.Homotopy.Composition.ExactFirst.comparisonOnHomotopy,
    Functor.LeftDerived.Homotopy.Composition.ExactFirst.counit,
    ModuleCat.derivedExtensionComplexCounit, Functor.LeftDerived.Homotopy.cochainCounit,
    Functor.LeftDerived.Homotopy.Composition.toDerivedIso,
    Functor.Homotopy.cochainIso, ExactFunctor.mapDerivedCategory,
    Functor.mapDerivedCategoryFactorsh, Functor.mapHomologicalComplexUpToQuasiIsoFactorsh,
    Category.assoc]
  let L := chaoticDerivedRestrict 𝒪 f
  let α := (chaoticSectionsExact 𝒪 V).obj.mapDerivedCategoryFactors.hom.app K
  let ε := (Functor.LeftDerived.Homotopy.counit
    (ModuleCat.extendScalars ((𝒪.val.map f.op).hom))).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((chaoticSectionsExact 𝒪 V).obj.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K))
  let τ := DerivedCategory.Q.map
    ((NatTrans.mapHomologicalComplex
      (SheafOfModules.RingedSite.BaseChange.natTrans.{u, v, max (max u v) w, 0} 𝒪 f)
      (ComplexShape.up ℤ)).app K)
  let β := (chaoticSectionsExact 𝒪 U).obj.mapDerivedCategoryFactors.inv.app K
  let T := ((ModuleCat.extendScalars ((𝒪.val.map f.op).hom)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj
      (((chaoticSectionsExact 𝒪 V).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let qT := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj T
  change L.map α ≫ ε ≫ 𝟙 _ ≫ DerivedCategory.Qh.map (𝟙 qT) ≫ τ ≫ β =
    L.map α ≫ L.map (𝟙 _) ≫ 𝟙 _ ≫ ε ≫ 𝟙 _ ≫
      DerivedCategory.Qh.map (𝟙 qT) ≫ 𝟙 _ ≫ DerivedCategory.Q.map (𝟙 T) ≫ τ ≫ β
  simp
  exact congrArg (fun t ↦ L.map α ≫ ε ≫ 𝟙 (DerivedCategory.Qh.obj qT) ≫ t)
    (Category.id_comp (τ ≫ β)).symm

end Derived

namespace Chaotic

/-- The canonical quasi-coherence property for derived modules on the chaotic ringed site. -/
@[stacks 0GYV "canonical quasi-coherence property"]
abbrev isQuasiCoherent : ObjectProperty
    (RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) :=
  ModulesOnCategory.isQuasiCoherent 𝒪.1 (chaoticRGamma 𝒪)
    (chaoticDerivedRestrict 𝒪) (chaoticComparison 𝒪)

/-- The full subcategory of canonically quasi-coherent derived modules on a category equipped
with the chaotic topology. -/
@[stacks 0GYV "canonical quasi-coherent derived-module subcategory"]
abbrev QC := (isQuasiCoherent 𝒪).FullSubcategory

/-- Membership in `Chaotic.QC 𝒪` is invertibility of every canonical derived base-change
comparison. -/
@[simp, stacks 0GYV "canonical quasi-coherence membership"]
theorem mem_iff (K : RingedSite.Hom.ModuleDerived.{max (max u v) w}
    (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) :
    isQuasiCoherent 𝒪 K ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V), IsIso ((chaoticComparison 𝒪 f).app K) := Iff.rfl

/-- Every canonical derived base-change map of an object of `Chaotic.QC 𝒪` is an
isomorphism. -/
@[stacks 0GYV "canonical quasi-coherent comparison isomorphism"]
theorem comparison_isIso (K : QC 𝒪) {U V : C} (f : U ⟶ V) :
    IsIso ((chaoticComparison 𝒪 f).app K.obj) := K.property f

end Chaotic

end CategoryTheory.ModulesOnCategory
