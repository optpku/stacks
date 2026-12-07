module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.FiniteLimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Affine
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Limits in chosen pro-étale slices

Weakly étale objects of a chosen big pro-étale slice form a full subcategory
with pullbacks, equalizers, and the identity arrow as terminal object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

variable (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)

/-- Weakly étale objects of a chosen big pro-étale slice are closed under
pullbacks. -/
theorem smallObjectsIsClosedUnderPullbacks :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (smallObjects X S) WalkingCospan := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI : PreservesLimitsOfShape WalkingCospan (bigToScheme X S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget S ⋙ X.toScheme))
  refine ⟨?_⟩
  rintro U ⟨pres, hpres⟩
  have h : IsPullback
      (X.toScheme.map (pres.π.app .left).left)
      (X.toScheme.map (pres.π.app .right).left)
      (X.toScheme.map (pres.diag.map WalkingCospan.Hom.inl).left)
      (X.toScheme.map (pres.diag.map WalkingCospan.Hom.inr).left) :=
    IsPullback.of_isLimit_cone <| isLimitOfPreserves (bigToScheme X S) pres.isLimit
  change WeaklyEtale (X.toScheme.map U.hom)
  rw [show X.toScheme.map U.hom =
    X.toScheme.map (pres.π.app .left).left ≫
      X.toScheme.map (pres.diag.obj .left).hom by
        calc
          X.toScheme.map U.hom = X.toScheme.map
              ((pres.π.app .left).left ≫ (pres.diag.obj .left).hom) :=
            congrArg X.toScheme.map (Over.w (pres.π.app WalkingCospan.left)).symm
          _ = _ := X.toScheme.map_comp _ _]
  apply MorphismProperty.comp_mem (@WeaklyEtale) _ _
    (MorphismProperty.of_isPullback (P := @WeaklyEtale) h.flip ?_) (hpres .left)
  apply MorphismProperty.of_postcomp (@WeaklyEtale) _
    (X.toScheme.map (pres.diag.obj WalkingCospan.one).hom) (hpres .one)
  simpa only [← Functor.map_comp, Over.w, smallObjects] using hpres .right

/-- The canonical chosen small pro-étale carrier has pullbacks. -/
theorem smallSiteHasPullbacks : HasPullbacks (smallSite X S) := by
  letI := X.hasPullbacks
  letI := smallObjectsIsClosedUnderPullbacks X S
  infer_instance

/-- The source-scheme functor from the canonical chosen small pro-étale
carrier preserves pullbacks. -/
theorem smallToSchemePreservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (smallToScheme X S) := by
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI := smallObjectsIsClosedUnderPullbacks X S
  change PreservesLimitsOfShape WalkingCospan
    ((smallObjects X S).ι ⋙ Over.forget S ⋙ X.toScheme)
  infer_instance

/-- The small-site inclusion preserves finite limits, including the
represented identity object as terminal object. -/
theorem smallInclusion_preservesFiniteLimits :
    PreservesFiniteLimits (smallInclusion X S) := by
  letI := X.hasPullbacks
  let t : smallSite X S := ⟨Over.mk (𝟙 S), by
    change WeaklyEtale (X.toScheme.map (𝟙 S))
    rw [X.toScheme.map_id]
    infer_instance⟩
  let ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun U ↦ ObjectProperty.homMk (Over.homMk U.obj.hom (Category.comp_id _)))
    (by
      intro U f
      apply ObjectProperty.hom_ext
      apply (Over.forget S).map_injective
      change f.hom.left = U.obj.hom
      have h := Over.w f.hom
      change f.hom.left ≫ (𝟙 S) = U.obj.hom at h
      exact (Category.comp_id f.hom.left).symm.trans h)
  letI := ht.hasTerminal
  letI := smallSiteHasPullbacks X S
  letI := smallObjectsIsClosedUnderPullbacks X S
  letI : PreservesLimitsOfShape WalkingCospan (smallInclusion X S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (smallObjects X S).ι)
  letI : PreservesLimit (Functor.empty (smallSite X S)) (smallInclusion X S) :=
    preservesLimit_of_preserves_limit_cone ht
      ((isLimitMapConeEmptyConeEquiv (smallInclusion X S) t).symm Over.mkIdTerminal)
  letI : PreservesLimitsOfShape (Discrete PEmpty.{1}) (smallInclusion X S) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- The chosen big pro-étale slice over `S` has equalizers, constructed from
slice pullbacks and the terminal object `S/S`. -/
theorem bigSiteHasEqualizers : HasEqualizers (bigSite X S) := by
  letI := X.hasPullbacks
  letI : HasTerminal (bigSite X S) := Over.mkIdTerminal.hasTerminal
  letI : HasBinaryProducts (bigSite X S) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  exact hasEqualizers_of_hasPullbacks_and_binary_products

/-- The source-scheme functor from a chosen big pro-étale slice preserves
equalizers. -/
theorem bigToSchemePreservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair (bigToScheme X S) := by
  letI := X.hasPullbacks
  letI : HasTerminal (bigSite X S) := Over.mkIdTerminal.hasTerminal
  letI := X.spec.toScheme_preservesPullbacks
  let F := Over.post (X := S) X.toScheme
  letI : PreservesLimitsOfShape WalkingCospan
      (F ⋙ Over.forget (X.toScheme.obj S)) := by
    change PreservesLimitsOfShape WalkingCospan
      (Over.post X.toScheme ⋙ Over.forget (X.toScheme.obj S))
    rw [Over.post_forget_eq_forget_comp]
    infer_instance
  letI : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitsOfShape_of_reflects_of_preserves F (Over.forget (X.toScheme.obj S))
  let e : F.obj (Over.mk (𝟙 S)) ≅ Over.mk (𝟙 (X.toScheme.obj S)) :=
    eqToIso (congrArg Over.mk (X.toScheme.map_id S))
  letI : PreservesLimit (Functor.empty (bigSite X S)) F :=
    preservesLimit_of_preserves_limit_cone Over.mkIdTerminal
      ((isLimitMapConeEmptyConeEquiv F (Over.mk (𝟙 S))).symm
        (Over.mkIdTerminal.ofIso e.symm))
  letI : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  letI : PreservesFiniteLimits F := preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  have h : PreservesLimitsOfShape WalkingParallelPair
      (Over.post X.toScheme ⋙ Over.forget (X.toScheme.obj S)) := inferInstance
  rw [Over.post_forget_eq_forget_comp] at h
  exact h

/-- Weakly étale objects of a chosen big pro-étale slice are closed under
equalizers. -/
theorem smallObjectsIsClosedUnderEqualizers :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (smallObjects X S) WalkingParallelPair := by
  letI : (smallObjects X S).IsClosedUnderIsomorphisms := by
    change (MorphismProperty.overObj (MorphismProperty.inverseImage
      (@WeaklyEtale) X.toScheme)).IsClosedUnderIsomorphisms
    infer_instance
  letI := X.hasPullbacks
  letI := smallObjectsIsClosedUnderPullbacks X S
  letI : (smallObjects X S).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) := by
    change (MorphismProperty.overObj (MorphismProperty.inverseImage
      (@WeaklyEtale) X.toScheme)).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1})
    infer_instance
  letI : HasFiniteLimits (smallSite X S) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI := smallInclusion_preservesFiniteLimits X S
  letI : PreservesLimitsOfShape WalkingParallelPair (smallObjects X S).ι :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (smallInclusion X S))
  exact ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι _ _

/-- The canonical chosen small pro-étale carrier has equalizers. -/
theorem smallSiteHasEqualizers : HasEqualizers (smallSite X S) := by
  letI := X.hasPullbacks
  letI := smallObjectsIsClosedUnderEqualizers X S
  letI : HasEqualizers (bigSite X S) := bigSiteHasEqualizers X S
  infer_instance

/-- The source-scheme functor from the canonical chosen small pro-étale
carrier preserves equalizers. -/
theorem smallToSchemePreservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair (smallToScheme X S) := by
  letI := smallInclusion_preservesFiniteLimits X S
  letI := bigToSchemePreservesEqualizers X S
  exact inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair
    (smallInclusion X S ⋙ bigToScheme X S))

/-- The identity object `S/S` satisfies the small-site weakly étale
predicate. -/
theorem smallObjects_mk_id : smallObjects X S (Over.mk (𝟙 S)) :=
  ((X.toScheme.map_id S).symm ▸
    MorphismProperty.id_mem (@WeaklyEtale) (X.toScheme.obj S) :
      WeaklyEtale (X.toScheme.map (𝟙 S)))

/-- The identity object `S/S` as an object of the canonical chosen small
pro-étale carrier. -/
def smallTerminalObject : smallSite X S :=
  ⟨Over.mk (𝟙 S), smallObjects_mk_id X S⟩

/-- The canonical morphism from a chosen small pro-étale object to `S/S`. -/
def smallTerminalFrom (U : smallSite X S) :
    U ⟶ smallTerminalObject X S :=
  ObjectProperty.homMk (Over.homMk U.obj.hom (Category.comp_id _))

/-- Every morphism from a chosen small pro-étale object to `S/S` is the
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
pro-étale carrier. -/
noncomputable def smallTerminalObjectIsTerminal :
    IsTerminal (smallTerminalObject X S) :=
  IsTerminal.ofUniqueHom (smallTerminalFrom X S) (smallTerminalFrom_unique X S)

end AlgebraicGeometry.ChosenBigProetaleSite
