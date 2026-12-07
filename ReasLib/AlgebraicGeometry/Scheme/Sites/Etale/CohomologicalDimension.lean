module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension.ProperFiber

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A bound for the cohomological dimension of a quasi-compact and
quasi-separated scheme, expressed by vanishing of étale sheaf cohomology for
locally torsion abelian sheaves on the small étale site. -/
def cohomologicalDimensionBound (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (n : WithTop ℕ)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] : Prop :=
  ∀ (i : ℕ), n < (i : WithTop ℕ) →
    ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
      Sheaf.IsLocallyTorsion F →
        IsZero ((Sheaf.functorH X.smallEtaleTopology i).obj F)

/-- The cohomological dimension of a quasi-compact and quasi-separated scheme
is the least `n : WithTop ℕ` such that every locally torsion abelian sheaf on
its small étale site has vanishing cohomology in degrees strictly above `n`. -/
def cohomologicalDimension (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] : WithTop ℕ :=
  sInf {n : WithTop ℕ | cohomologicalDimensionBound X n}

/-- The scheme-level cohomological dimension satisfies its defining vanishing bound. -/
theorem cohomologicalDimension_isBound (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    cohomologicalDimensionBound X (cohomologicalDimension X) := sorry

/-- Every admissible vanishing bound is at least the scheme-level cohomological dimension. -/
theorem cohomologicalDimension_le_of_bound (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (n : WithTop ℕ)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (hn : cohomologicalDimensionBound X n) :
    cohomologicalDimension X ≤ n := sorry

namespace Hom

/-- A uniform fibre-dimension bound for a proper morphism gives the relative
étale cohomological-dimension bound `2 * n`. The target need not be quasi-compact. -/
theorem cohomologicalDimensionBound_of_isProper_fiberDimension_le
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {n : ℕ}
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (hdim : ∀ y : Y, f.fiberDimension y ≤ (n : WithBot ℕ∞)) :
    cohomologicalDimensionBound f (2 * n : ℕ) := by
  intro q hq F hF
  exact Etale.higherDirectImage_isZero_of_isProper_fiberDimension_le f hdim F hF
    (by exact_mod_cast hq)

/-- Proper direct image has a finite relative étale cohomological-dimension
bound over a quasi-compact target. The integer is existential proof data, not
a chosen global bound for proper morphisms with arbitrary targets. -/
theorem exists_cohomologicalDimensionBound_of_isProper_of_compactSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [CompactSpace Y]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    ∃ d : ℕ, cohomologicalDimensionBound f d := by
  obtain ⟨n, hn⟩ := FiniteType.exists_fiberDimensionAt_le f
  refine ⟨2 * n, cohomologicalDimensionBound_of_isProper_fiberDimension_le f ?_⟩
  intro y
  change topologicalKrullDim (f.fiber y) ≤ (n : WithBot ℕ∞)
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun z ↦ ?_
  have hpoint (x : X) (y : Y) (hxy : f x = y) (z : f.fiber y)
      (hz : f.fiberι y z = x) : topologicalKrullDimAt z ≤ (n : WithBot ℕ∞) := by
    subst y
    have he : z = f.asFiber x :=
      (f.fiberι (f x)).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
    simpa only [he, fiberDimensionAt] using hn x
  exact hpoint (f.fiberι y z) y (f.fiberHomeo y z).property z rfl

/-- The finite bound above implies finiteness of the relative cohomological
dimension; quasi-compactness is required only of the target. -/
theorem cohomologicalDimension_ne_top_of_isProper_of_compactSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [CompactSpace Y]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    cohomologicalDimension f ≠ ⊤ := by
  obtain ⟨d, hd⟩ := exists_cohomologicalDimensionBound_of_isProper_of_compactSpace f
  have hle : cohomologicalDimension f ≤ (d : WithTop ℕ) := sInf_le hd
  intro h
  simpa [h] using hle

/-- On each quasi-compact small étale neighbourhood of the target, proper
direct image has finite relative cohomological dimension. This does not impose
a uniform bound as the neighbourhood varies. -/
theorem cohomologicalDimension_ne_top_of_isProper_on_quasiCompact_etale
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (U : Y.Etale) [CompactSpace U.left]
    [HasSheafify (pullback f (show U.left ⟶ Y from U.hom)).smallEtaleTopology
      AddCommGrpCat.{u}]
    [HasSheafify U.left.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions
      (Sheaf (pullback f (show U.left ⟶ Y from U.hom)).smallEtaleTopology
        AddCommGrpCat.{u})] :
    cohomologicalDimension (pullback.snd f (show U.left ⟶ Y from U.hom)) ≠ ⊤ := by
  exact cohomologicalDimension_ne_top_of_isProper_of_compactSpace
    (pullback.snd f (show U.left ⟶ Y from U.hom))

end Hom

end AlgebraicGeometry.Scheme

end
