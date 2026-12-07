module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FppfEtale.Adjunction
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fppf and étale cohomology of algebraic spaces

For an algebraic space `X` over a scheme `S`, étale cohomology of an abelian
sheaf `F` (resp. `K ∈ D⁺(X_étale)`) agrees with fppf cohomology of `a_X⁻¹ F`
(resp. `a_X⁻¹ K`).
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.FppfEtale
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open CategoryTheory.Functor.RightDerived
open scoped GrothendieckTopologyDerivedSections

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FppfEtale

-- Pin the Abelian-induced additive and zero-morphism structures used by the
-- ordinary and total derived functors.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms
set_option backward.isDefEq.respectTransparency false

/-- A sections comparison is canonical if its restriction to every small étale
chart is the section induced by the adjunction unit. This specifies the actual
map, including its action on sections, rather than only its endpoints. -/
def IsCanonicalSectionsComparison {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X))) : Prop :=
  ∀ (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (s : (globalSections X).obj F) (U : smallEtaleSite X),
    ((aInverseAb X).obj F).obj.map
        (Over.homMk ((relocalizationFunctor (𝟙 X)).obj U).hom (Category.comp_id _) :
          (relocalizationFunctor (𝟙 X)).obj U ⟶ Over.mk (𝟙 X)).op
        ((α.app F) s) =
      ((aAdjunction X).unit.app F).hom.app (Opposite.op U)
        (s.hom.app (Opposite.op U)
          (Sheaf.constantIntegerSheafOne.{u + 1, u, u + 1} (smallEtaleTopology X) (Opposite.op U)))

/-- Derive a specified sections comparison using the universal property of total
right derived functors. The construction does not choose an isomorphism. -/
def derivedSectionsComparison {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X))) :
    Cochain.functor (globalSections X) ⟶ (aInverseAb X).mapDerivedCategory ⋙
      RΓ[(fppfTopology S).over X](Over.mk (𝟙 X)) := by
  letI := Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (Cochain.toDerived (globalSections X))
    (DerivedCategory.Q :
      CochainComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) ℤ ⥤ _)
    (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
  exact (Cochain.functor (globalSections X)).rightDerivedDesc
    (Cochain.unit (globalSections X))
    (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _
    (Functor.whiskerRight
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)) DerivedCategory.Q ≫
      Cochain.ExactFirst.unit (ExactFunctor.of (aInverseAb X))
        (siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X))))

/-- The derived comparison is characterized by the termwise sections map before
localization. -/
theorem derivedSectionsComparison_fac {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X))) :
    Cochain.unit (globalSections X) ≫
      Functor.whiskerLeft DerivedCategory.Q (derivedSectionsComparison X α) =
    Functor.whiskerRight
        (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)) DerivedCategory.Q ≫
      Cochain.ExactFirst.unit (ExactFunctor.of (aInverseAb X))
        (siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X))) := by
  exact (Cochain.functor (globalSections X)).rightDerived_fac
    (Cochain.unit (globalSections X))
    (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _ _

/-- Use the canonical composition isomorphism to express the derived comparison
with the existing composite bounded-below inverse image as target. -/
def plusDerivedSectionsComparison {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    (Cochain.functor (globalSections X)).obj K.obj ⟶
      (RΓ[(fppfTopology S).over X](Over.mk (𝟙 X))).obj
        (DerivedCategory.Plus.ι.obj ((aInverseAbPlus X).obj K)) :=
  (derivedSectionsComparison X α).app K.obj ≫
    (RΓ[(fppfTopology S).over X](Over.mk (𝟙 X))).map
      (ExactFunctor.MapDerivedCategory.compObjIso (etalePiExact X)
        (comparisonTopologyPullbackAbExact etale_le_fppf X) K.obj).hom

/-- The comparison on ordinary cohomology derives the specified sections square. -/
def cohomologyComparison {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (q : ℕ) :=
  Functor.RightDerived.exactSquareApp (globalSections X)
    (siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (aInverseAb X) (𝟭 AddCommGrpCat.{u + 1})
    ((Functor.rightUnitor _).hom ≫ α) q F

/-- There is a unique sections comparison with the chartwise adjunction-unit
formula. Its canonical ordinary and bounded-below derived comparisons are
invertible (Stacks 0DGH). This is a proposition: no data are selected from its
proof. -/
theorem existsUnique_canonicalSectionsComparison {S : Scheme.{u}} (X : AlgebraicSpace S) :
    ∃ α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)),
      (IsCanonicalSectionsComparison X α ∧
        ∀ β, IsCanonicalSectionsComparison X β → β = α) ∧
      (∀ (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (q : ℕ),
        IsIso (cohomologyComparison X α F q)) ∧
      (∀ K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}),
        IsIso (plusDerivedSectionsComparison X α K)) := sorry

/-- Every sections comparison satisfying the chartwise unit formula induces an
isomorphism on ordinary cohomology. -/
theorem cohomologyComparison_isIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (hα : IsCanonicalSectionsComparison X α)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIso (cohomologyComparison X α F q) := by
  obtain ⟨β, hβ⟩ := existsUnique_canonicalSectionsComparison X
  rw [hβ.1.2 α hα]
  exact hβ.2.1 F q

/-- Every sections comparison satisfying the chartwise unit formula induces an
isomorphism on bounded-below derived sections. -/
theorem plusDerivedSectionsComparison_isIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (hα : IsCanonicalSectionsComparison X α)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    IsIso (plusDerivedSectionsComparison X α K) := by
  obtain ⟨β, hβ⟩ := existsUnique_canonicalSectionsComparison X
  rw [hβ.1.2 α hα]
  exact hβ.2.2 K

/-- The canonical comparison on hypercohomology is the homology of the derived
sections comparison. -/
def plusCohomologyComparison {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    (q : ℤ) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
    (plusDerivedSectionsComparison X α K)

/-- The canonical hypercohomology comparison is invertible in every integer degree. -/
theorem plusCohomologyComparison_isIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    (α : globalSections X ⟶ aInverseAb X ⋙
      siteAbelianSectionsFunctor ((fppfTopology S).over X) (Over.mk (𝟙 X)))
    (hα : IsCanonicalSectionsComparison X α)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    (q : ℤ) : IsIso (plusCohomologyComparison X α K q) := by
  letI := plusDerivedSectionsComparison_isIso X α hα K
  exact Functor.map_isIso _ _

/-- For an algebraic space `X` over a scheme `S` and an abelian
sheaf `F` on `X_étale`, étale cohomology `H^q(X_étale, F)` agrees with fppf
cohomology `H^q_fppf(X, a_X⁻¹ F)`. -/
@[stacks 0DGH]
theorem cohomology_aInverseImage {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIsomorphic (etaleCohomology X F q)
      (((siteAbelianSectionsFunctor ((fppfTopology S).over X)
          (Over.mk (𝟙 X))).rightDerived q).obj ((aInverseAb X).obj F)) := by
  obtain ⟨α, hα⟩ := existsUnique_canonicalSectionsComparison X
  exact ⟨@asIso _ _ _ _ (cohomologyComparison X α F q) (hα.2.1 F q)⟩

/-- For an algebraic space `X` over a scheme `S` and
`K ∈ D⁺(X_étale)`, étale hypercohomology `H^q(X_étale, K)` agrees with fppf
hypercohomology `H^q_fppf(X, a_X⁻¹ K)`. -/
@[stacks 0DGH]
theorem plusCohomology_aInverseImage {S : Scheme.{u}} {X : AlgebraicSpace S}
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    (q : ℤ) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((Cochain.functor (globalSections X)).obj (DerivedCategory.Plus.ι.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((RΓ[(fppfTopology S).over X](Over.mk (𝟙 X))).obj
          (DerivedCategory.Plus.ι.obj ((aInverseAbPlus X).obj K)))) := by
  obtain ⟨α, hα⟩ := existsUnique_canonicalSectionsComparison X
  exact ⟨(DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).mapIso
    (@asIso _ _ _ _ (plusDerivedSectionsComparison X α K) (hα.2.2 K))⟩

/-- Inverse image `a_X⁻¹` of the constant abelian sheaf on `X_étale` is isomorphic to
the constant abelian sheaf on `(Spaces/X)_fppf`. -/
theorem aInverseAb_obj_constantSheaf {S : Scheme.{u}} {X : AlgebraicSpace S}
    (A : AddCommGrpCat.{u + 1}) :
    IsIsomorphic
      ((aInverseAb X).obj
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj A))
      ((constantSheaf ((fppfTopology S).over X) AddCommGrpCat.{u + 1}).obj A) :=
  sorry

/-- For an algebraic space `X` over a scheme `S` and an abelian
group `A`, étale cohomology of the constant sheaf with value `A` agrees with fppf
cohomology of the constant sheaf with value `A`. -/
@[stacks 0DGH]
theorem cohomology_constant {S : Scheme.{u}} {X : AlgebraicSpace S}
    (A : AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIsomorphic
      (etaleCohomology X
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj A) q)
      (((siteAbelianSectionsFunctor ((fppfTopology S).over X)
          (Over.mk (𝟙 X))).rightDerived q).obj
        ((constantSheaf ((fppfTopology S).over X) AddCommGrpCat.{u + 1}).obj A)) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.FppfEtale

end

end
