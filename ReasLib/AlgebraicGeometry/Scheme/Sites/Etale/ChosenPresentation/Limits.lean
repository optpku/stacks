module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ChosenPresentation.Affine

/-!
# Pullbacks in chosen étale sites

This file records pullback and terminal-object properties of the canonical
chosen small, big-affine, and small-affine étale carriers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.ChosenBigEtaleSite

variable (X : ChosenBigEtaleSite.{u, v}) (S : X.carrier)

/-- The carrier of a chosen big étale presentation has pullbacks. -/
theorem carrierHasPullbacks : Limits.HasPullbacks X.carrier :=
  X.hasPullbacks

/-- Étale objects of a chosen big étale slice are closed under pullbacks. -/
theorem smallObjectsIsClosedUnderPullbacks :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (smallObjects X S) Limits.WalkingCospan := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan (bigToScheme X S) :=
    inferInstanceAs (Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (Over.forget S ⋙ X.toScheme))
  refine ⟨?_⟩
  rintro U ⟨pres, hpres⟩
  have h : IsPullback
      (X.toScheme.map (pres.π.app .left).left)
      (X.toScheme.map (pres.π.app .right).left)
      (X.toScheme.map (pres.diag.map Limits.WalkingCospan.Hom.inl).left)
      (X.toScheme.map (pres.diag.map Limits.WalkingCospan.Hom.inr).left) :=
    IsPullback.of_isLimit_cone <| isLimitOfPreserves (bigToScheme X S) pres.isLimit
  change Etale (X.toScheme.map U.hom)
  rw [show X.toScheme.map U.hom =
    X.toScheme.map (pres.π.app .left).left ≫
      X.toScheme.map (pres.diag.obj .left).hom by
        calc
          X.toScheme.map U.hom = X.toScheme.map
              ((pres.π.app .left).left ≫ (pres.diag.obj .left).hom) :=
            congrArg X.toScheme.map (Over.w (pres.π.app Limits.WalkingCospan.left)).symm
          _ = _ := X.toScheme.map_comp _ _]
  apply MorphismProperty.comp_mem (@Etale) _ _
    (MorphismProperty.of_isPullback (P := @Etale) h.flip ?_) (hpres .left)
  apply MorphismProperty.of_postcomp (@Etale) _
    (X.toScheme.map (pres.diag.obj Limits.WalkingCospan.one).hom) (hpres .one)
  simpa only [← Functor.map_comp, Over.w, smallObjects] using hpres .right

/-- The canonical chosen small étale carrier has pullbacks. -/
theorem smallSiteHasPullbacks : Limits.HasPullbacks (smallSite X S) := by
  letI := X.hasPullbacks
  letI := smallObjectsIsClosedUnderPullbacks X S
  infer_instance

/-- The source-scheme functor from the canonical chosen small étale carrier
preserves pullbacks. -/
theorem smallToSchemePreservesPullbacks :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (smallToScheme X S) := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI := smallObjectsIsClosedUnderPullbacks X S
  change Limits.PreservesLimitsOfShape Limits.WalkingCospan
    ((smallObjects X S).ι ⋙ Over.forget S ⋙ X.toScheme)
  infer_instance

/-- Affine-source objects of the canonical chosen big étale slice are closed
under pullbacks. -/
theorem bigAffineObjectsIsClosedUnderPullbacks :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (bigAffineObjects X S) Limits.WalkingCospan := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan (bigToScheme X S) :=
    inferInstanceAs (Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (Over.forget S ⋙ X.toScheme))
  refine ⟨?_⟩
  rintro U ⟨pres, hpres⟩
  have h : IsPullback
      (X.toScheme.map (pres.π.app .left).left)
      (X.toScheme.map (pres.π.app .right).left)
      (X.toScheme.map (pres.diag.map Limits.WalkingCospan.Hom.inl).left)
      (X.toScheme.map (pres.diag.map Limits.WalkingCospan.Hom.inr).left) :=
    IsPullback.of_isLimit_cone <| isLimitOfPreserves (bigToScheme X S) pres.isLimit
  change IsAffine (X.toScheme.obj U.left)
  letI : IsAffine (X.toScheme.obj (pres.diag.obj .left).left) := hpres .left
  letI : IsAffine (X.toScheme.obj (pres.diag.obj .right).left) := hpres .right
  letI : IsAffine (X.toScheme.obj (pres.diag.obj .one).left) := hpres .one
  exact IsAffine.of_isPullback h

/-- The canonical chosen big affine étale carrier has pullbacks. -/
theorem bigAffineSiteHasPullbacks :
    Limits.HasPullbacks (bigAffineSite X S) := by
  letI := X.hasPullbacks
  letI := bigAffineObjectsIsClosedUnderPullbacks X S
  infer_instance

/-- The source-scheme functor from the canonical chosen big affine étale
carrier preserves pullbacks. -/
theorem bigAffineToSchemePreservesPullbacks :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (bigAffineToScheme X S) := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI := bigAffineObjectsIsClosedUnderPullbacks X S
  change Limits.PreservesLimitsOfShape Limits.WalkingCospan
    ((bigAffineObjects X S).ι ⋙ Over.forget S ⋙ X.toScheme)
  infer_instance

/-- Affine-source objects of the canonical chosen small étale carrier are
closed under pullbacks. -/
theorem smallAffineObjectsIsClosedUnderPullbacks :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (smallAffineObjects X S) Limits.WalkingCospan := by
  letI := X.hasPullbacks
  letI := smallSiteHasPullbacks X S
  letI := smallToSchemePreservesPullbacks X S
  refine ⟨?_⟩
  rintro U ⟨pres, hpres⟩
  have h : IsPullback
      ((smallToScheme X S).map (pres.π.app .left))
      ((smallToScheme X S).map (pres.π.app .right))
      ((smallToScheme X S).map (pres.diag.map Limits.WalkingCospan.Hom.inl))
      ((smallToScheme X S).map (pres.diag.map Limits.WalkingCospan.Hom.inr)) :=
    IsPullback.of_isLimit_cone <| isLimitOfPreserves (smallToScheme X S) pres.isLimit
  change IsAffine ((smallToScheme X S).obj U)
  letI : IsAffine ((smallToScheme X S).obj (pres.diag.obj .left)) := hpres .left
  letI : IsAffine ((smallToScheme X S).obj (pres.diag.obj .right)) := hpres .right
  letI : IsAffine ((smallToScheme X S).obj (pres.diag.obj .one)) := hpres .one
  exact IsAffine.of_isPullback h

/-- The canonical chosen small affine étale carrier has pullbacks. -/
theorem smallAffineSiteHasPullbacks :
    Limits.HasPullbacks (smallAffineSite X S) := by
  letI := smallSiteHasPullbacks X S
  letI := smallAffineObjectsIsClosedUnderPullbacks X S
  infer_instance

/-- The source-scheme functor from the canonical chosen small affine étale
carrier preserves pullbacks. -/
theorem smallAffineToSchemePreservesPullbacks :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (smallAffineToScheme X S) := by
  letI := smallSiteHasPullbacks X S
  letI := smallAffineObjectsIsClosedUnderPullbacks X S
  letI := smallToSchemePreservesPullbacks X S
  change Limits.PreservesLimitsOfShape Limits.WalkingCospan
    ((smallAffineObjects X S).ι ⋙ smallToScheme X S)
  infer_instance

/-- The identity object `S/S` is terminal in the canonical chosen big étale
slice. -/
noncomputable def bigSiteIdentityTerminal :
    Limits.IsTerminal (Over.mk (𝟙 S) : bigSite X S) :=
  Over.mkIdTerminal

/-- The identity object `S/S` as an object of the canonical chosen small
étale carrier. -/
def smallTerminalObject : smallSite X S :=
  ⟨Over.mk (𝟙 S), by
    change Etale (X.toScheme.map (𝟙 S))
    exact (X.toScheme.map_id S).symm ▸
      (inferInstance : Etale (𝟙 (X.toScheme.obj S)))⟩

/-- The canonical morphism from a chosen small étale object to `S/S`. -/
def smallTerminalFrom (U : smallSite X S) :
    U ⟶ smallTerminalObject X S :=
  ObjectProperty.homMk (Over.homMk U.obj.hom (by
    change U.obj.hom ≫ 𝟙 S = U.obj.hom
    exact Category.comp_id _))

/-- Every morphism from a chosen small étale object to `S/S` is the
canonical one. -/
theorem smallTerminalFrom_unique (U : smallSite X S)
    (f : U ⟶ smallTerminalObject X S) :
    f = smallTerminalFrom X S U := by
  apply ObjectProperty.hom_ext
  apply (Over.forget S).map_injective
  change f.hom.left = U.obj.hom
  have h := Over.w f.hom
  change f.hom.left ≫ (𝟙 S) = U.obj.hom at h
  exact (Category.comp_id f.hom.left).symm.trans h

/-- The identity object `S/S` is terminal in the canonical chosen small
étale carrier. -/
noncomputable def smallTerminalObjectIsTerminal :
    Limits.IsTerminal (smallTerminalObject X S) :=
  Limits.IsTerminal.ofUniqueHom (smallTerminalFrom X S)
    (smallTerminalFrom_unique X S)

end AlgebraicGeometry.ChosenBigEtaleSite
