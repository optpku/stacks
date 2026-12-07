module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Refinements of fppf covers

Fppf covers of affine schemes have finite refinements by affine open subschemes
of their members.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Fppf

/-- An fppf cover of an affine scheme has a finite affine fppf refinement whose
component maps into the original cover are open immersions. -/
theorem exists_finite_affineRefinement {T : Scheme.{u}} [IsAffine T]
    (𝒰 : T.Cover Scheme.fppfPrecoverage) :
    ∃ (𝒱 : T.AffineCover
        ((@Flat) ⊓ (@LocallyOfFinitePresentation : CategoryTheory.MorphismProperty Scheme)))
        (f : 𝒱.cover ⟶ 𝒰),
      Finite 𝒱.I₀ ∧ ∀ j, IsOpenImmersion (f.h₀ j) := by
  letI : Scheme.JointlySurjective Scheme.fppfPrecoverage := by
    change Scheme.JointlySurjective (Scheme.precoverage _)
    infer_instance
  letI : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap (𝒰 := 𝒰) (fun i ↦ by
      letI : Flat (𝒰.f i) := (𝒰.map_prop i).1
      letI : LocallyOfFinitePresentation (𝒰.f i) := (𝒰.map_prop i).2
      exact Scheme.Hom.isOpenMap _)
  exact QuasiCompactCover.exists_hom 𝒰

/-- Pullback of an fppf cover, using the actual categorical fibre products. -/
noncomputable def pullbackCover {T T' : Scheme.{u}}
    (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage) (f : T' ⟶ T) :
    T'.Cover.{v} Scheme.fppfPrecoverage :=
  𝒰.pullback₁ f

/-- Composition of fppf covers, indexed by the dependent sum of their indices. -/
def composeCover {T : Scheme.{u}} (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage)
    (𝒱 : ∀ i, (𝒰.X i).Cover.{w} Scheme.fppfPrecoverage) :
    T.Cover.{max v w} Scheme.fppfPrecoverage :=
  𝒰.bind 𝒱

/-- The fibre products of pairs of pieces give a common fppf refinement. -/
noncomputable def commonRefinement {T : Scheme.{u}}
    (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage)
    (𝒱 : T.Cover.{w} Scheme.fppfPrecoverage) :
    T.Cover.{max v w} Scheme.fppfPrecoverage :=
  𝒰.inter 𝒱

/-- The first projection of the common refinement. -/
noncomputable def commonRefinementFst {T : Scheme.{u}}
    (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage)
    (𝒱 : T.Cover.{w} Scheme.fppfPrecoverage) :
    (commonRefinement 𝒰 𝒱).toPreZeroHypercover.Hom 𝒰.toPreZeroHypercover :=
  PreZeroHypercover.interFst _ _

/-- The second projection of the common refinement. -/
noncomputable def commonRefinementSnd {T : Scheme.{u}}
    (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage)
    (𝒱 : T.Cover.{w} Scheme.fppfPrecoverage) :
    (commonRefinement 𝒰 𝒱).toPreZeroHypercover.Hom 𝒱.toPreZeroHypercover :=
  PreZeroHypercover.interSnd _ _

/-- Both projections have the specified structure arrow to the base. -/
theorem commonRefinement_projections {T : Scheme.{u}}
    (𝒰 : T.Cover.{v} Scheme.fppfPrecoverage)
    (𝒱 : T.Cover.{w} Scheme.fppfPrecoverage)
    (i : (commonRefinement 𝒰 𝒱).I₀) :
    (commonRefinementFst 𝒰 𝒱).h₀ i ≫
        𝒰.f ((commonRefinementFst 𝒰 𝒱).s₀ i) = (commonRefinement 𝒰 𝒱).f i ∧
      (commonRefinementSnd 𝒰 𝒱).h₀ i ≫
        𝒱.f ((commonRefinementSnd 𝒰 𝒱).s₀ i) = (commonRefinement 𝒰 𝒱).f i :=
  ⟨(commonRefinementFst 𝒰 𝒱).w₀ i, (commonRefinementSnd 𝒰 𝒱).w₀ i⟩

end AlgebraicGeometry.Scheme.Fppf
