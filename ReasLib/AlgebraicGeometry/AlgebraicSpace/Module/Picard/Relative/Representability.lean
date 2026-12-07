module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative.ExactSequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Representability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace RelativePicard

/-- The rigidified Picard stack, when fibred in setoids, has an algebraic
space of fibre classes. This is the algebraic-stack-to-space step in 0D2C;
the setoid hypothesis is supplied by 0D2B at the consumer below. -/
theorem fiberClassSheaf_isAlgebraicSpaceOver {S : Scheme.{u}} {X B : AlgebraicSpace S}
    (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [Flat f] [FinitePresentation f] [Proper f]
    [Functor.IsFibered.InSetoids (Picard.WithSection.p f σ hσ)] :
    IsAlgebraicSpaceOver (Picard.WithSection.fiberClassSheaf f σ hσ).obj := sorry

/-- Descent along `X ⟶ B` reduces representability to the actual self-base-change
`X ×_B X ⟶ X`. Preservation of the geometric hypotheses is part of this
descent obligation; its premise is the section-case proof for that morphism,
not a chosen representing algebraic space or an arbitrary comparison iso. -/
theorem isAlgebraicSpaceOver_of_selfBaseChange {S : Scheme.{u}} {X B : AlgebraicSpace S}
    (f : X ⟶ B) [Flat f] [FinitePresentation f] [Proper f]
    [Hom.IsIsoBaseChangeStructurePushforward f]
    (h : ∀ [Flat (pullback.snd f f)] [FinitePresentation (pullback.snd f f)]
      [Proper (pullback.snd f f)] [Hom.IsIsoBaseChangeStructurePushforward (pullback.snd f f)],
      IsAlgebraicSpaceOver (picardFunctor (pullback.snd f f)).obj) :
    IsAlgebraicSpaceOver (picardFunctor f).obj := sorry

end RelativePicard

/-- With a section, 0D2B supplies setoids and the geometric class sheaf is
identified with the Picard sheaf by the comparison coming from 0D28. -/
theorem picardFunctor_isAlgebraicSpaceOver_of_section {S : Scheme.{u}}
    {X B : AlgebraicSpace S} (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [Flat f] [FinitePresentation f] [Proper f]
    [Hom.IsIsoBaseChangeStructurePushforward f] :
    IsAlgebraicSpaceOver (picardFunctor f).obj := by
  letI := Picard.WithSection.instIsFiberedInSetoids f σ hσ
  obtain ⟨Y, π, ⟨e⟩⟩ := RelativePicard.fiberClassSheaf_isAlgebraicSpaceOver f σ hσ
  exact ⟨Y, π, ⟨(sheafToPresheaf (SchemesOver.fppfTopology B) (Type (u + 1))).mapIso
    (RelativePicard.fiberClassSheafToPicardIso f σ hσ
      (Hom.IsIsoBaseChangeStructurePushforward.isIso_baseChange (f := f))).symm ≪≫ e⟩⟩

/-- The relative Picard functor of a flat, finitely presented, proper morphism
of algebraic spaces is an algebraic space if the canonical structure-sheaf map
`O_T ⟶ f_{T,*} O_{X_T}` is an isomorphism for every scheme over the base. -/
theorem picardFunctor_isAlgebraicSpaceOver {S : Scheme.{u}} {X B : AlgebraicSpace S}
    (f : X ⟶ B) [Flat f] [FinitePresentation f] [Proper f]
    [Hom.IsIsoBaseChangeStructurePushforward f] :
    IsAlgebraicSpaceOver (picardFunctor f).obj := by
  apply RelativePicard.isAlgebraicSpaceOver_of_selfBaseChange f
  intro _ _ _ _
  exact picardFunctor_isAlgebraicSpaceOver_of_section (pullback.snd f f)
    (pullback.lift (𝟙 X) (𝟙 X) (by simp)) (pullback.lift_snd _ _ _)

end AlgebraicGeometry.AlgebraicSpace
