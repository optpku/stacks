module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty.AffineCriterion
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Affine

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.IsAffineHom

/-- Affineness is preserved by finite coproducts of arrows, checked on the
canonical open cover of the target coproduct. -/
theorem sigmaMap {ι : Type v} [Finite ι]
    {X Y : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, IsAffineHom (f i)) :
    IsAffineHom (Limits.Sigma.map f) := by
  rw [MorphismProperty.iff_of_zeroHypercover_target
    (P := @IsAffineHom) (sigmaOpenCover Y)]
  intro i
  have hpb : IsPullback (Sigma.ι X i) (f i) (Limits.Sigma.map f) (Sigma.ι Y i) := by
    apply ((FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct Y))
      (Cofan.mk (∐ X) (Sigma.ι X)) (Discrete.natTrans (fun i ↦ f i.as)) (Limits.Sigma.map f)
      (NatTrans.ext (funext fun ⟨j⟩ => (Limits.Sigma.ι_map f j).symm))
      (.of_discrete _)).mp ⟨coproductIsCoproduct X⟩ ⟨i⟩
  change IsAffineHom (pullback.snd (Limits.Sigma.map f) (Sigma.ι Y i))
  rw [← hpb.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsAffineHom)]
  exact hf i

instance isStableUnderFiniteCoproducts :
    MorphismProperty.IsStableUnderFiniteCoproducts
      (@IsAffineHom : MorphismProperty Scheme.{u}) where
  isStableUnderCoproductsOfShape J :=
    MorphismProperty.IsStableUnderCoproductsOfShape.mk (@IsAffineHom) J
      (fun _ _ _ _ f hf ↦ sigmaMap f hf)

/-- Affine scheme morphisms satisfy effective descent for fpqc coverings. -/
theorem satisfiesDescentFpqc :
    CategoryTheory.MorphismProperty.SatisfiesDescent
      (@AlgebraicGeometry.IsAffineHom :
        CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u}) .fpqc := by
  apply MorphismProperty.SatisfiesDescent.of_affine _ .fpqc
    (by simp [DescentTopology.fpqc, DescentTopology.zariski])
  intro X S _ _ p hp D hD
  have hp' : Function.Surjective p.base ∧ Flat p :=
    (Scheme.singleton_mem_precoverage_iff _ p).mp hp.2
  letI : Surjective p := ⟨hp'.1⟩
  letI : Flat p := hp'.2
  letI : IsAffineHom (D.obj PUnit.unit.{1}).hom := hD
  exact Scheme.DescentData.Affine.isEffective p D

end AlgebraicGeometry.IsAffineHom
