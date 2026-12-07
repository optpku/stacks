module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Reduction
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Normalization and scheme reduction

The normalization morphism factors through the reduction, and the resulting
map is the normalization morphism of the reduction up to canonical isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

/-- The reduction inclusion identifies the underlying topological spaces. -/
noncomputable def reductionHomeomorph (X : Scheme.{u}) : X.reduction ≃ₜ X :=
  X.reductionι.isEmbedding.toHomeomorph |>.trans
    ((Homeomorph.setCongr (show Set.range X.reductionι = Set.univ by
      rw [Scheme.IdealSheafData.range_subschemeι, X.support_nilradical]; rfl)).trans
        (Homeomorph.Set.univ X))

/-- Reduction preserves the generic points, via the underlying homeomorphism. -/
noncomputable def reductionGenericPointsEquiv (X : Scheme.{u}) :
    genericPoints X.reduction ≃ genericPoints X := by
  have mapsTo {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
      (e : A ≃ₜ B) : Set.MapsTo e (genericPoints A) (genericPoints B) := by
    intro a ha
    have h := image_mem_irreducibleComponents_of_isPreirreducible_fiber e
      e.continuous e.isOpenMap
      (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
      e.surjective ha
    rwa [e.image_closure, Set.image_singleton] at h
  refine
    { toFun := fun η ↦ ⟨reductionHomeomorph X η.1, ?_⟩
      invFun := fun η ↦ ⟨(reductionHomeomorph X).symm η.1, ?_⟩
      left_inv := fun _ ↦ Subtype.ext ((reductionHomeomorph X).symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext ((reductionHomeomorph X).apply_symm_apply _) }
  · exact mapsTo (reductionHomeomorph X) η.2
  · exact mapsTo (reductionHomeomorph X).symm η.2

/-- The reduction inclusion induces an isomorphism on residue fields. -/
theorem reductionResidueFieldMapIsIso (X : Scheme.{u}) (x : X.reduction) :
    IsIso (X.reductionι.residueFieldMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(X.reductionι.residueFieldMap x).hom.injective, ?_⟩
  intro r
  obtain ⟨a, rfl⟩ := X.reduction.residue_surjective x r
  obtain ⟨b, rfl⟩ := X.reductionι.stalkMap_surjective x a
  exact ⟨X.residue (X.reductionι x) b,
    ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap X.reductionι x) b⟩

/-- The generic-point residue-field coproducts of a scheme and its reduction agree. -/
noncomputable def genericPointCoproductReductionIso (X : Scheme.{u}) :
    genericPointSpectrumCoproduct X.reduction ≅ genericPointSpectrumCoproduct X :=
  Sigma.whiskerEquiv (reductionGenericPointsEquiv X) fun η ↦
    letI := reductionResidueFieldMapIsIso X η.1
    (Scheme.Spec.mapIso (asIso (X.reductionι.residueFieldMap η.1)).op).symm

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct comparison respects the maps to the original scheme. -/
@[reassoc]
theorem genericPointCoproductReductionIso_to (X : Scheme.{u}) :
    (genericPointCoproductReductionIso X).hom ≫ genericPointSpectrumCoproductTo X =
      genericPointSpectrumCoproductTo X.reduction ≫ X.reductionι := by
  apply Sigma.hom_ext
  intro η
  dsimp only [genericPointCoproductReductionIso, Sigma.whiskerEquiv]
  rw [Sigma.ι_comp_map'_assoc]
  change Spec.map (X.reductionι.residueFieldMap η.1) ≫
      Sigma.ι (fun ξ : genericPoints X ↦ Spec (X.residueField ξ.1))
        (reductionGenericPointsEquiv X η) ≫ genericPointSpectrumCoproductTo X = _
  rw [genericPointSpectrumCoproductTo_ι]
  change Spec.map (X.reductionι.residueFieldMap η.1) ≫
      X.fromSpecResidueField (X.reductionι η.1) = _
  simpa only [genericPointSpectrumCoproductTo_ι_assoc] using
    X.reductionι.SpecMap_residueFieldMap_fromSpecResidueField η.1

section

variable (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]

omit [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] in
private theorem genericCoproductIsReduced : IsReduced (genericPointSpectrumCoproduct X) := by
  let f := fun η : genericPoints X ↦ Spec (X.residueField η.1)
  haveI (i : (sigmaOpenCover f).I₀) : IsReduced ((sigmaOpenCover f).X i) := by
    change IsReduced (Spec (X.residueField i.1))
    infer_instance
  exact IsReduced.of_openCover _ (sigmaOpenCover f)

/-- Nilpotent sections vanish on the normalization, which is reduced. -/
theorem nilradical_le_normalizationTo_ker : X.nilradical ≤ X.normalizationTo.ker := by
  letI := genericCoproductIsReduced X
  intro U r hr
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change r ∈ _root_.nilradical Γ(X, U) at hr
  have hn : IsNilpotent r := mem_nilradical.mp hr
  exact isNilpotent_iff_eq_zero.mp (hn.map (X.normalizationTo.app U).hom)

/-- The canonical normalization morphism, factored through the reduction by the
closed-immersion universal property. -/
noncomputable def normalizationToReduction : X.normalization ⟶ X.reduction :=
  IsClosedImmersion.lift X.reductionι X.normalizationTo (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact nilradical_le_normalizationTo_ker X)

/-- The reduction factor recovers the normalization morphism. -/
@[reassoc (attr := simp)]
theorem normalizationToReduction_comp :
    normalizationToReduction X ≫ X.reductionι = X.normalizationTo :=
  IsClosedImmersion.lift_fac _ _ _

instance normalizationToReductionIsIntegral : IsIntegralHom (normalizationToReduction X) := by
  haveI : IsIntegralHom (normalizationToReduction X ≫ X.reductionι) := by
    rw [normalizationToReduction_comp]
    infer_instance
  exact IsIntegralHom.of_comp _ X.reductionι

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Normalization is unchanged by passing to the reduction. The two maps are obtained
from the relative-normalization universal property. -/
noncomputable def normalizationReductionIso : X.normalization ≅ X.reduction.normalization := by
  let f := genericPointSpectrumCoproductTo X
  let g := genericPointSpectrumCoproductTo X.reduction
  let e := genericPointCoproductReductionIso X
  have he : e.hom ≫ f = g ≫ X.reductionι := genericPointCoproductReductionIso_to X
  have h₁ : f = (e.inv ≫ g.toNormalization) ≫ (g.fromNormalization ≫ X.reductionι) := by
    simp only [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc]
    rw [← he]
    simp
  let h := f.normalizationDesc (e.inv ≫ g.toNormalization)
    (g.fromNormalization ≫ X.reductionι) h₁
  have h₂ : g = (e.hom ≫ f.toNormalization) ≫ normalizationToReduction X := by
    apply (cancel_mono X.reductionι).mp
    rw [Category.assoc, Category.assoc, normalizationToReduction_comp]
    simpa [Category.assoc, f] using he.symm
  let k := g.normalizationDesc (e.hom ≫ f.toNormalization) (normalizationToReduction X) h₂
  have hh : h ≫ g.fromNormalization = normalizationToReduction X := by
    apply (cancel_mono X.reductionι).mp
    simpa [h, Category.assoc] using
      (f.normalizationDesc_comp (e.inv ≫ g.toNormalization)
        (g.fromNormalization ≫ X.reductionι) h₁).trans
          (normalizationToReduction_comp X).symm
  have hk : k ≫ normalizationToReduction X = g.fromNormalization :=
    g.normalizationDesc_comp _ _ h₂
  have hto : f.toNormalization ≫ h = e.inv ≫ g.toNormalization :=
    f.toNormalization_normalizationDesc _ _ h₁
  have kto : g.toNormalization ≫ k = e.hom ≫ f.toNormalization :=
    g.toNormalization_normalizationDesc _ _ h₂
  refine ⟨h, k, ?_, ?_⟩
  · apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · rw [← Category.assoc, hto, Category.assoc, kto, Iso.inv_hom_id_assoc]
      exact (Category.comp_id f.toNormalization).symm
    · rw [Category.assoc]
      change h ≫ k ≫ X.normalizationTo = X.normalizationTo
      rw [← normalizationToReduction_comp X,
        ← Category.assoc k, hk, ← Category.assoc h, hh]
    · exact Category.id_comp _
  · apply Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization
    · rw [← Category.assoc, kto, Category.assoc, hto, Iso.hom_inv_id_assoc]
      exact (Category.comp_id g.toNormalization).symm
    · rw [Category.assoc, hh, hk]
    · exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- The normalization comparison respects the structure maps to the reduction. -/
@[reassoc (attr := simp)]
theorem normalizationReductionIso_hom_comp :
    (normalizationReductionIso X).hom ≫ X.reduction.normalizationTo =
      normalizationToReduction X := by
  apply (cancel_mono X.reductionι).mp
  rw [Category.assoc, normalizationToReduction_comp]
  dsimp only [normalizationReductionIso]
  exact Scheme.Hom.normalizationDesc_comp _ _ _ _

end

/-- The normalization morphism of a scheme factors through its reduction. -/
theorem factorsThroughReduction (X : Scheme.{u})
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] :
    ∃ νred : X.normalization ⟶ X.reduction,
      νred ≫ X.reductionι = X.normalizationTo :=
  ⟨normalizationToReduction X, normalizationToReduction_comp X⟩

/-- A factor of the normalization morphism through the reduction identifies the
normalization with the normalization of the reduction. -/
theorem reductionFactorIsNormalization (X : Scheme.{u})
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    {νred : X.normalization ⟶ X.reduction}
    (hνred : νred ≫ X.reductionι = X.normalizationTo) :
    ∃ e : X.normalization ≅ X.reduction.normalization,
      νred = e.hom ≫ X.reduction.normalizationTo := by
  refine ⟨normalizationReductionIso X, ?_⟩
  rw [normalizationReductionIso_hom_comp]
  apply (cancel_mono X.reductionι).mp
  rw [hνred, normalizationToReduction_comp]

end AlgebraicGeometry.Scheme.Normalization

namespace AlgebraicGeometry.Scheme.Normalization

set_option backward.defeqAttrib.useBackward true

set_option backward.isDefEq.respectTransparency false in
/-- At a reduced stalk of a locally Noetherian scheme, the reduction inclusion
induces an isomorphism on local rings. The inverse is certified using the actual
closed-immersion lift of `Spec` of that local ring. -/
theorem reductionStalkMapIsIso (X : Scheme.{u}) [IsLocallyNoetherian X] (y : X.reduction)
    [_root_.IsReduced (X.presheaf.stalk (X.reductionι y))] :
    IsIso (X.reductionι.stalkMap y) := by
  let f := X.fromSpecStalk (X.reductionι y)
  have hker : X.reductionι.ker ≤ f.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    intro U r hr
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    change r ∈ _root_.nilradical Γ(X, U) at hr
    exact isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp hr).map (f.app U).hom)
  let g := IsClosedImmersion.lift X.reductionι f hker
  have hg : g ≫ X.reductionι = f := IsClosedImmersion.lift_fac _ _ _
  have hp : g (IsLocalRing.closedPoint (X.presheaf.stalk (X.reductionι y))) = y := by
    apply X.reductionι.isEmbedding.injective
    change (g ≫ X.reductionι) _ = _
    rw [hg]
    exact Scheme.fromSpecStalk_closedPoint
  have hi : IsIso (Scheme.stalkClosedPointTo (g ≫ X.reductionι)) := by
    rw [hg]
    change IsIso (Scheme.stalkClosedPointTo (X.fromSpecStalk (X.reductionι y)))
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  have hinj : Function.Injective (X.reductionι.stalkMap
      (g (IsLocalRing.closedPoint (X.presheaf.stalk (X.reductionι y))))).hom := by
    have hc := (ConcreteCategory.bijective_of_isIso
      (Scheme.stalkClosedPointTo (g ≫ X.reductionι))).1
    rw [Scheme.stalkClosedPointTo_comp] at hc
    change Function.Injective ((Scheme.stalkClosedPointTo g).hom ∘
      (X.reductionι.stalkMap (g (IsLocalRing.closedPoint
        (X.presheaf.stalk (X.reductionι y))))).hom) at hc
    exact Function.Injective.of_comp hc
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (X.reductionι.stalkMap y).hom
  exact ⟨hp ▸ hinj, X.reductionι.stalkMap_surjective y⟩

/-- The nilradical closed subscheme is reduced, using the radical criterion
for the existing closed-subscheme construction. -/
theorem reductionIsReduced (X : Scheme.{u}) : IsReduced X.reduction := by
  apply (Scheme.IdealSheafData.subscheme_isReduced_iff_radical_eq X.nilradical).mpr
  ext U : 2
  exact Ideal.radical_idem _

end AlgebraicGeometry.Scheme.Normalization
