module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.QuasiCompact
public import ReasLib.CategoryTheory.Sites.QuasiCompact.TestSet.Cohomology

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Equalizers of maps of affine étale charts admit finite affine representable covers.
This is the remaining geometric clause of the cohomological basis criterion. -/
theorem affineEtaleObjects.surjective_equalizer
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U U' : smallEtaleSite X} (a b : U ⟶ U')
    (hU : affineEtaleObjects X U) (hU' : affineEtaleObjects X U') :
    ∃ K : Sheaf (smallEtaleTopology X) (Type (u + 1)),
      K ∈ GrothendieckTopology.QuasiCompact.TestSet.finiteRepresentableCoproducts
        (smallEtaleTopology X) (affineEtaleObjects X) ∧
      ∃ π : K ⟶ equalizer ((smallEtaleTopology X).sheafifiedRepresentableMap a)
          ((smallEtaleTopology X).sheafifiedRepresentableMap b),
        Sheaf.IsLocallySurjective π := sorry

/-- The existing affine refining basis, with its equalizer-cover clause, is a
cohomological basis on the same small étale site. -/
instance affineEtaleObjects.instCohomologyBasis
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] :
    GrothendieckTopology.Cohomology.Basis (smallEtaleTopology X) (affineEtaleObjects X) where
  toRefiningBasis := inferInstance
  surjective_equalizer {_ _} a b hU hU' :=
    affineEtaleObjects.surjective_equalizer X a b hU hU'

/-- Filtered colimits of abelian étale sheaves commute with cohomology on a
quasi-compact absolutely quasi-separated algebraic space: the canonical comparison
from the colimit of cohomology to the cohomology of the colimit is an isomorphism.
The site has object universe `u + 1` and Hom universe `u`. The general theorem's
independent coefficient universe is instantiated with `u + 1`, as is its Ext
universe. Thus this uses the original coefficient category directly, without
silently replacing it by the site's smaller Hom universe. -/
@[stacks 073E]
instance functorH_colimitComparison_isIso
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    {I : Type (u + 1)} [Category.{u + 1} I] [IsFiltered I]
    (ℱ : I ⥤ Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [HasColimit ℱ] (p : ℕ)
    [HasColimit (ℱ ⋙ Sheaf.functorH (smallEtaleTopology X) p)] :
    IsIso (colimit.post ℱ (Sheaf.functorH (smallEtaleTopology X) p)) :=
  GrothendieckTopology.Cohomology.colimitComparison_isIso (smallEtaleTopology X)
    (GrothendieckTopology.QuasiCompact.TestSet.finiteRepresentableCoproducts
      (smallEtaleTopology X) (affineEtaleObjects X)) ℱ p

end AlgebraicGeometry.AlgebraicSpace
