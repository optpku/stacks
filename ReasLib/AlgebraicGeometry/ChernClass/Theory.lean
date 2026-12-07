module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ReasLib.AlgebraicGeometry.ChernClass.Domain
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.RankLocus

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped BigOperators

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

/-- A graded cohomology theory on a geometric `Domain`, satisfying Stacks 0FI4 (1)--(5).
The geometric domain is the explicit parameter `D`; the seven fields are
cohomological data and properties; the projective-bundle equivalence and O(P′) class are
computed, rather than supplied as redundant caches. -/
structure CohomologyTheory
    {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w}) (D : Domain toScheme)
    (A : Cᵒᵖ ⥤ RingCat.{x})
    (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
    [∀ X, GradedAlgebra (Agrade X)] where
  /-- Pullback preserves every homogeneous degree. -/
  pullback_mem : ∀ {X' X : C} (f : X' ⟶ X) (i : ℕ) (a : Agrade X i),
    A.map f.op a ∈ Agrade X' i
  /-- Stacks 0FI4 (2): cohomology takes a decomposition into complementary clopen subschemes to a product. -/
  clopenProduct : ∀ (X : C) (U : (toScheme.obj X).Opens)
      (hU : IsClopen (U : Set (toScheme.obj X))),
    Function.Bijective fun a : A.obj (Opposite.op X) ↦
      (A.map (D.clopenInclusion X U hU).op a,
        A.map (D.clopenInclusion X (clopenComplement U hU) hU.compl).op a)
  /-- The additive first Chern class with values in degree one. -/
  firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1
  /-- Stacks 0FI4 (1): first Chern classes are central in the cohomology algebra. -/
  firstChernClass_central : ∀ (X : C) (L : (toScheme.obj X).PicardGroup)
      (a : A.obj (Opposite.op X)),
    (firstChernClass X L : A.obj (Opposite.op X)) * a =
      a * (firstChernClass X L : A.obj (Opposite.op X))
  /-- Stacks 0FI4 (3): first Chern classes commute with pullback. -/
  firstChernClass_naturality : ∀ {X' X : C} (f : X' ⟶ X)
      (L : (toScheme.obj X).PicardGroup),
    A.map f.op (firstChernClass X L : A.obj (Opposite.op X)) =
      (firstChernClass X'
        (Scheme.Hom.picardPullback (toScheme.map f) L) : A.obj (Opposite.op X'))
  /-- Stacks 0FI4 (4): the displayed projective-bundle map is bijective. -/
  projectiveBundleMap_bijective : ∀ (X : C)
      (E : ObjectProperty.FullSubcategory
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
      (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj),
    Function.Bijective fun a : Fin r → A.obj (Opposite.op X) ↦
      ∑ i : Fin r,
        (firstChernClass (D.projectiveBundle X E)
          (tautologicalPicardClass
            (toScheme.map (D.projectiveBundleProjection X E)) E.obj
            (D.projectiveBundleRepresentation X E)) :
              A.obj (Opposite.op (D.projectiveBundle X E))) ^ i.1 *
          A.map (D.projectiveBundleProjection X E).op (a i)
  /-- Stacks 0FI4 (5): a class vanishing on the quotient divisor is annihilated by its first Chern class. -/
  cartierVanishing : ∀ (X : C)
      (E F : ObjectProperty.FullSubcategory
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
      (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank (r + 1) E.obj)
      (h_F : Scheme.Modules.IsFiniteLocallyFreeOfRank r F.obj)
      (q : E ⟶ F) (h_q : Epi q.hom)
      (a : A.obj (Opposite.op (D.projectiveBundle X E))),
    A.map (D.projectiveBundleQuotient q h_q).op a = 0 →
      a * (firstChernClass (D.projectiveBundle X E)
        (D.quotientDivisorClass X E F r h_E h_F q h_q) :
          A.obj (Opposite.op (D.projectiveBundle X E))) = 0

namespace CohomologyTheory

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
variable {A : Cᵒᵖ ⥤ RingCat.{x}}
    {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
    [∀ X, GradedAlgebra (Agrade X)]

/-- Compatibility projection returning the supplied geometric domain parameter. -/
abbrev domain {D : Domain toScheme} (_S : CohomologyTheory toScheme D A Agrade) :
    Domain toScheme := D

/-- Compatibility projection to the geometric domain. -/
abbrev compactSpace {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.compactSpace _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev quasiSeparatedSpace {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.quasiSeparatedSpace _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenObject {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenObject _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenIso {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenIso _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenInclusion {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenInclusion _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenInclusion_map {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenInclusion_map _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenFactor {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenFactor _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev clopenFactor_map {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.clopenFactor_map _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundle {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundle _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundleProjection {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundleProjection _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundleRepresentation {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundleRepresentation _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundlePullback {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundlePullback _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundlePullback_map {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundlePullback_map _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundlePullback_comm {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundlePullback_comm _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundlePullback_isPullback {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundlePullback_isPullback _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundleQuotient {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundleQuotient _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundleQuotient_map {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundleQuotient_map _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev projectiveBundleQuotient_isClosed {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.projectiveBundleQuotient_isClosed _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev quotient_isEffectiveCartier {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.quotient_isEffectiveCartier _ _ toScheme S.domain

/-- Compatibility projection to the geometric domain. -/
abbrev quotientDivisorClass {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) := @Domain.quotientDivisorClass _ _ toScheme S.domain

/-- Internal grading follows from the supplied `GradedAlgebra`, without an extra axiom. -/
theorem grading_isInternal {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) (X : C) :
    DirectSum.IsInternal (Agrade X) :=
  DirectSum.Decomposition.isInternal (Agrade X)

/-- The equivalence derived from the explicit map and axiom 0FI4 (4). -/
def projectiveBundleEquiv {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) (X : C)
      (E : ObjectProperty.FullSubcategory
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
      (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj) :
    (Fin r → A.obj (Opposite.op X)) ≃
      A.obj (Opposite.op (S.projectiveBundle X E)) :=
  Equiv.ofBijective (fun a ↦
      ∑ i : Fin r,
        (S.firstChernClass (S.projectiveBundle X E)
          (tautologicalPicardClass
            (toScheme.map (S.projectiveBundleProjection X E)) E.obj
            (S.projectiveBundleRepresentation X E)) :
              A.obj (Opposite.op (S.projectiveBundle X E))) ^ i.1 *
          A.map (S.projectiveBundleProjection X E).op (a i)
    ) (S.projectiveBundleMap_bijective X E r h_E)

/-- The derived equivalence evaluates to the displayed sum. -/
theorem projectiveBundleEquiv_apply {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) (X : C)
      (E : ObjectProperty.FullSubcategory
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
      (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank r E.obj)
      (a : Fin r → A.obj (Opposite.op X)) :
    S.projectiveBundleEquiv X E r h_E a =
      ∑ i : Fin r,
        (S.firstChernClass (S.projectiveBundle X E)
          (tautologicalPicardClass
            (toScheme.map (S.projectiveBundleProjection X E)) E.obj
            (S.projectiveBundleRepresentation X E)) :
              A.obj (Opposite.op (S.projectiveBundle X E))) ^ i.1 *
          A.map (S.projectiveBundleProjection X E).op (a i) := rfl

/-- The quotient class is the Picard class of the actual associated divisor sheaf. -/
theorem quotientDivisorClass_spec {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) (X : C)
      (E F : ObjectProperty.FullSubcategory
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
      (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank (r + 1) E.obj)
      (h_F : Scheme.Modules.IsFiniteLocallyFreeOfRank r F.obj)
      (q : E ⟶ F) (h_q : Epi q.hom) :
    S.quotientDivisorClass X E F r h_E h_F q h_q =
      @Scheme.Modules.picardClass (toScheme.obj (S.projectiveBundle X E))
        (@Scheme.effectiveCartierDivisorAssociatedSheaf
          (toScheme.obj (S.projectiveBundle X E)) inferInstance
          (RingedSpace.Hom.idealSheafSubobject
            (toScheme.map (S.projectiveBundleQuotient q h_q)).toShHom)
          ⟨Scheme.Modules.Invertible.tensorRight_isEquivalence
            (S.quotient_isEffectiveCartier X E F r h_E h_F q h_q).invertibleIdealSheaf⟩)
        (@Scheme.effectiveCartierDivisorAssociatedSheaf_isInvertible
          (toScheme.obj (S.projectiveBundle X E)) inferInstance
          (RingedSpace.Hom.idealSheafSubobject
            (toScheme.map (S.projectiveBundleQuotient q h_q)).toShHom)
          ⟨Scheme.Modules.Invertible.tensorRight_isEquivalence
            (S.quotient_isEffectiveCartier X E F r h_E h_F q h_q).invertibleIdealSheaf⟩) := rfl

/-- The quotient-divisor class in a theory is canonically the Picard class of the associated
invertible sheaf of the effective Cartier divisor. -/
theorem quotientDivisorClass_eq
    {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
    {A : Cᵒᵖ ⥤ RingCat.{x}}
    {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
    [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade)
    (X : C)
    (E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) (h_E : Scheme.Modules.IsFiniteLocallyFreeOfRank (r + 1) E.obj)
    (h_F : Scheme.Modules.IsFiniteLocallyFreeOfRank r F.obj)
    (q : E ⟶ F) (h_q : Epi q.hom) :
    S.quotientDivisorClass X E F r h_E h_F q h_q =
      @Scheme.Modules.picardClass (toScheme.obj (S.projectiveBundle X E))
        (@Scheme.effectiveCartierDivisorAssociatedSheaf
          (toScheme.obj (S.projectiveBundle X E)) inferInstance
          (RingedSpace.Hom.idealSheafSubobject
            (toScheme.map (S.projectiveBundleQuotient q h_q)).toShHom)
          ⟨Scheme.Modules.Invertible.tensorRight_isEquivalence
            (S.quotient_isEffectiveCartier X E F r h_E h_F q h_q).invertibleIdealSheaf⟩)
        (@Scheme.effectiveCartierDivisorAssociatedSheaf_isInvertible
          (toScheme.obj (S.projectiveBundle X E)) inferInstance
          (RingedSpace.Hom.idealSheafSubobject
            (toScheme.map (S.projectiveBundleQuotient q h_q)).toShHom)
          ⟨Scheme.Modules.Invertible.tensorRight_isEquivalence
            (S.quotient_isEffectiveCartier X E F r h_E h_F q h_q).invertibleIdealSheaf⟩) := rfl


section CanonicalRankDescent

variable {D : Domain toScheme}
  (S : CohomologyTheory toScheme D A Agrade)

/-- The categorical object presenting the actual rank locus, including the empty loci. -/
def chernRankObject (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) : C :=
  S.domain.clopenObject X (@Scheme.Modules.rankClopen _ E.obj E.property r).toOpens
    (@Scheme.Modules.fiberFinrank_isClopen _ E.obj E.property r)

/-- The inclusion of a rank branch in the original scheme. -/
def chernRankInclusion (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) : S.chernRankObject X E r ⟶ X :=
  D.clopenInclusion X (@Scheme.Modules.rankClopen _ E.obj E.property r).toOpens
    (@Scheme.Modules.fiberFinrank_isClopen _ E.obj E.property r)

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the rank-locus restriction along the domain's specified isomorphism
preserves its constant rank. This is a property, not a choice of a restricted bundle. -/
theorem chernRankBundle_rank (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r : ℕ) : Scheme.Modules.IsFiniteLocallyFreeOfRank r
      (Scheme.VectorBundleK0.pullbackObj (toScheme.map (S.chernRankInclusion X E r)) E).obj := by
  letI := E.property
  let U := Scheme.Modules.rankClopen E.obj r
  let e := D.clopenIso X U.toOpens (Scheme.Modules.fiberFinrank_isClopen E.obj r)
  letI : Scheme.Modules.IsFiniteLocallyFreeOfRank r
      ((Scheme.Modules.pullback (Scheme.Opens.ι U.toOpens)).obj E.obj) :=
    Scheme.Modules.rankClopenPullback_isFiniteLocallyFreeOfRank E.obj r
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank r
      ((Scheme.Modules.pullback (Scheme.Opens.ι U.toOpens) ⋙
        Scheme.Modules.pullback e.hom).obj E.obj) :=
    Scheme.Modules.pullback_isFiniteLocallyFreeOfRank e.hom
      ((Scheme.Modules.pullback (Scheme.Opens.ι U.toOpens)).obj E.obj) r
  have hcomp : Scheme.Modules.IsFiniteLocallyFreeOfRank r
      ((Scheme.Modules.pullback (e.hom ≫ Scheme.Opens.ι U.toOpens)).obj E.obj) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
      ((Scheme.Modules.pullbackComp e.hom (Scheme.Opens.ι U.toOpens)).app E.obj)
  exact (D.clopenInclusion_map X U.toOpens
    (Scheme.Modules.fiberFinrank_isClopen E.obj r)).symm ▸ hcomp

/-- The canonical restriction map to all rank branches. Only finitely many branches
are nonempty, by quasi-compactness; the remaining factors are zero rings. -/
def chernRankRestriction (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    A.obj (Opposite.op X) ⟶ RingCat.of
      (∀ r : ℕ, A.obj (Opposite.op (S.chernRankObject X E r))) :=
  RingCat.ofHom
    { toFun := fun a r ↦ A.map (S.chernRankInclusion X E r).op a
      map_one' := funext fun r ↦ map_one _
      map_mul' := fun a b ↦ funext fun r ↦ map_mul _ a b
      map_zero' := funext fun r ↦ map_zero _
      map_add' := fun a b ↦ funext fun r ↦ map_add _ a b }

/-- Finite clopen descent, applied to the rank decomposition. The morphism to invert
is specified above; no arbitrary gluing isomorphism is supplied. -/
theorem chernRankRestriction_isIso [toScheme.Faithful] (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    IsIso (S.chernRankRestriction X E) := sorry

end CanonicalRankDescent

end CohomologyTheory

end AlgebraicGeometry.ChernClass
