module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.QuotientStack.AbstractGroup
public import ReasLib.AlgebraicGeometry.QuotientStack.ConstantGroup.PublicComparison

/-!
# Quotients by abstract group actions

The common universe of the group and the base scheme supplies the size restriction
needed to represent the constant sheaf by the coproduct group scheme.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Remark 95.15.5. The abstract-group quotient is equivalent over the fppf base
to the quotient by its induced constant-group-scheme action. -/
@[stacks 0371] #check
  (AlgebraicGeometry.QuotientStack.BaseChange.equivalent_baseChange :
    ∀ {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}
      (ρ : G →* Aut X),
      AlgebraicGeometry.QuotientStack.AbstractGroup.stack ρ ≌
        AlgebraicGeometry.QuotientStack.BaseChange.stack ρ)

#check (AlgebraicGeometry.QuotientStack.AbstractGroup.stack :
  ∀ {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}
    (_ρ : G →* Aut X), StackOver.Groupoids (Scheme.fppfTopology.over S))

#check (AlgebraicGeometry.QuotientStack.AbstractGroup.stack_p :
  ∀ {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}
    (ρ : G →* Aut X),
    (AlgebraicGeometry.QuotientStack.AbstractGroup.stack ρ).p =
      AlgebraicGeometry.QuotientStack.AbstractGroup.forget ρ)

#check (AlgebraicGeometry.QuotientStack.BaseChange.constantSheaf_represented :
  ∀ (S : Scheme.{u}) (G : GrpCat.{u}),
    IsIsomorphic (AlgebraicGeometry.QuotientStack.AbstractGroup.constantGroupSheaf S G).obj
      (yonedaGrp.obj (ConstantGroup.baseChange S G)))

#check (AlgebraicGeometry.QuotientStack.BaseChange.equivalent_baseChange_isEquivalence :
  ∀ {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}
    (ρ : G →* Aut X),
    StackOver.Groupoids.Hom.IsEquivalence
      (AlgebraicGeometry.QuotientStack.BaseChange.equivalent_baseChange ρ).hom)

-- The public quotient has explicit cartesian comparisons in both directions.
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafHom
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafCartesian
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafFunctor_w
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafObj_carrier
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafObj_target
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafMap_hom
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toAbstractFunctor_w

-- Conversely, the sheaf torsor has a specified total presheaf and public object;
-- evaluation supplies the unit/counit and the explicit based equivalence.
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicObj
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicObj_carrier
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicObj_target
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.totalSectionIso

-- The public comparison has an explicit reverse functor, evaluation unit and
-- counit, and a based quasi-inverse.  The abstract-group route is their
-- composite with the existing AbstractGroup ↔ BaseChange transport.
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicFunctor
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicEvaluationIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicUnitIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicCounitIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicQuasiInverse
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.equivalent_public
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.equivalent_public_abstract
#check @AlgebraicGeometry.QuotientStack.BaseChange.equivalent_baseChange_groupAction

-- Structure points and specified pullback comparisons.
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.structureProjection
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicObj_structure
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicMap_over
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_fac
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_fac
#check @AlgebraicGeometry.QuotientStack.GroupAction.atlasComparison
#check @AlgebraicGeometry.QuotientStack.GroupAction.trivialAtlas_structure
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_isHomLift
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_isHomLift
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_unique
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_unique
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackCarrierIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_over
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_equivariant
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_triangle

#check @AlgebraicGeometry.QuotientStack.GroupAction.preStructureComparison
#check @AlgebraicGeometry.QuotientStack.GroupAction.structureComparison
#check @AlgebraicGeometry.QuotientStack.GroupAction.structureComparison_spec
#check @AlgebraicGeometry.QuotientStack.GroupAction.atlas_structure
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackCarrierIso
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_equivariant
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_triangle
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPullbackIso_evaluation
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicPullbackIso_evaluation

#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.pullbackComparison_self

#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.pullbackComparison_comp

-- The triangles refer to the same explicit evaluation components above.
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toPublicHom
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicUnitHom
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicUnitInv
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafCounitHom
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafCounitInv
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicTriangle_forward
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.publicTriangle_reverse
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.equivalent_public_abstract_comparison

#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.preSheafComparison
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.preSheafComparison_naturality
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafPreFunctor_map_base
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.preSheafLabel
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.preSheafComparison_right_inverse
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.trivialAtlasSheafComparison
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.atlasSheafComparison
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.atlasSheaf_structure
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.preSheafComparison_over

#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafStructureFunctor_obj
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.sheafStructureFunctor_map_arrow
#check @AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison.toSheafStructureComparison
