module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.MapOver
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Actual morphisms from relative-spectrum points

The inverse direction of the hom correspondence is constructed on the pulled
back affine cover using the supplied algebra-map components and native Γ–Spec.
It does not extract a morphism from a representability certificate.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

/-- The actual scheme map supplied by a relative-spectrum point on one affine base open. -/
def relativeSpectrumPointMapAffine (A : S.QcAlgebraUnder) (p : relativeSpectrumPair A T)
    (U : S.affineOpens) : pullback p.1 (U : S.Opens).ι ⟶ (relativeSpectrumOver A).scheme :=
  (pullbackRestrictIsoRestrict p.1 (U : S.Opens)).hom ≫
    (p.1 ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫
      Spec.map ((InducedCategory.Hom.hom p.2.right).app (op (U : S.Opens))) ≫
        colimit.ι (relativeSpectrumNativeGluingData A).functor U

set_option backward.isDefEq.respectTransparency false in
/-- The specified Γ–Spec maps agree along inclusions in the pulled-back affine cover. -/
theorem relativeSpectrumPointMapAffine_compatible (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) {U V : S.affineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (S.directedAffineCover.pullback₁ p.1) h ≫
        relativeSpectrumPointMapAffine A p V =
      relativeSpectrumPointMapAffine A p U := by
  let hUV : (U : S.Opens) ≤ (V : S.Opens) := leOfHom h
  let hpre := p.1.preimage_mono hUV
  have ht : Scheme.Cover.trans (S.directedAffineCover.pullback₁ p.1) h ≫
      (pullbackRestrictIsoRestrict p.1 (V : S.Opens)).hom =
      (pullbackRestrictIsoRestrict p.1 (U : S.Opens)).hom ≫ T.homOfLE hpre := by
    apply (cancel_mono (p.1 ⁻¹ᵁ (V : S.Opens)).ι).1
    simp only [Category.assoc, pullbackRestrictIsoRestrict_hom_ι,
      Scheme.homOfLE_ι]
    exact Scheme.Cover.trans_map (S.directedAffineCover.pullback₁ p.1) h
  have hn :
      (InducedCategory.Hom.hom p.2.right).app (op (V : S.Opens)) ≫
        T.presheaf.map (homOfLE hpre).op =
      qcAlgebraSectionRestrict A hUV ≫
        (InducedCategory.Hom.hom p.2.right).app (op (U : S.Opens)) :=
    ((InducedCategory.Hom.hom p.2.right).naturality (homOfLE hUV).op).symm
  simp only [relativeSpectrumPointMapAffine, ← Category.assoc]
  rw [ht]
  simp only [Category.assoc]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc, hn, Spec.map_comp_assoc]
  exact congrArg
    (fun g ↦ (pullbackRestrictIsoRestrict p.1 (U : S.Opens)).hom ≫
      (p.1 ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫
        Spec.map ((InducedCategory.Hom.hom p.2.right).app (op (U : S.Opens))) ≫ g)
    (colimit.w (relativeSpectrumNativeGluingData A).functor h)

/-- Glue the point's actual affine maps to a morphism into the constructed relative spectrum. -/
def relativeSpectrumPointMap (A : S.QcAlgebraUnder) (p : relativeSpectrumPair A T) :
    T ⟶ (relativeSpectrumOver A).scheme :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected (S.directedAffineCover.pullback₁ p.1)
    (fun (U : S.affineOpens) ↦ relativeSpectrumPointMapAffine A p U)
    (relativeSpectrumPointMapAffine_compatible A p)

set_option backward.isDefEq.respectTransparency false in
/-- The affine Γ–Spec formula lies over the given base morphism, by the algebra-map law. -/
theorem relativeSpectrumPointMapAffine_toBase (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) (U : S.affineOpens) :
    relativeSpectrumPointMapAffine A p U ≫ (relativeSpectrumOver A).π =
      pullback.fst p.1 (U : S.Opens).ι ≫ p.1 := by
  have ha : qcAlgebraStructureMap A U ≫
      (InducedCategory.Hom.hom p.2.right).app (op (U : S.Opens)) = p.1.app U :=
    NatTrans.congr_app (congrArg InducedCategory.Hom.hom p.2.w) (op (U : S.Opens))
  change (pullbackRestrictIsoRestrict p.1 (U : S.Opens)).hom ≫
    (p.1 ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫
      Spec.map ((InducedCategory.Hom.hom p.2.right).app (op (U : S.Opens))) ≫
        colimit.ι (relativeSpectrumNativeGluingData A).functor U ≫
          (relativeSpectrumNativeGluingData A).toBase = _
  rw [(relativeSpectrumNativeGluingData A).ι_toBase]
  change _ ≫ _ ≫ _ ≫
    (Spec.map (qcAlgebraStructureMap A U) ≫ U.2.isoSpec.inv) ≫
      (U : S.Opens).ι = _
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, ha, Scheme.Opens.toSpecΓ_naturality_assoc]
  simp only [IsAffineOpen.toSpecΓ_isoSpec_inv_assoc,
    pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc, pullback.condition]

/-- The point-to-morphism construction preserves the given base morphism. -/
theorem relativeSpectrumPointMap_toBase (A : S.QcAlgebraUnder) (p : relativeSpectrumPair A T) :
    relativeSpectrumPointMap A p ≫ (relativeSpectrumOver A).π = p.1 := by
  apply Scheme.Cover.hom_ext (S.directedAffineCover.pullback₁ p.1)
  intro U
  rw [relativeSpectrumPointMap,
    Scheme.OpenCover.map_glueMorphismsOfLocallyDirected_assoc]
  exact relativeSpectrumPointMapAffine_toBase A p U

set_option maxHeartbeats 800000 in
/-- The point-to-morphism map computes on each pulled-back affine base chart. -/
theorem relativeSpectrumPointMap_affine (A : S.QcAlgebraUnder) (p : relativeSpectrumPair A T)
    (U : S.affineOpens) :
    pullback.fst p.1 (U : S.Opens).ι ≫ relativeSpectrumPointMap A p =
      relativeSpectrumPointMapAffine A p U := by
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    (S.directedAffineCover.pullback₁ p.1)
    (fun U ↦ relativeSpectrumPointMapAffine A p U)
    (relativeSpectrumPointMapAffine_compatible A p) U

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the universal point and applying Γ–Spec recovers the given morphism
on each pulled-back affine chart. -/
theorem relativeSpectrumPointMapAffine_pullback (A : S.QcAlgebraUnder)
    (t : T ⟶ (relativeSpectrumOver A).scheme) (U : S.affineOpens) :
    relativeSpectrumPointMapAffine A
        (relativeSpectrumPairPullbackMap A t (relativeSpectrumOver A).point) U =
      pullback.fst (t ≫ (relativeSpectrumOver A).π) (U : S.Opens).ι ≫ t := by
  change (pullbackRestrictIsoRestrict (t ≫ (relativeSpectrumOver A).π)
    (U : S.Opens)).hom ≫
    ((t ≫ (relativeSpectrumOver A).π) ⁻¹ᵁ (U : S.Opens)).toSpecΓ ≫
    Spec.map (((InducedCategory.Hom.hom
      (relativeSpectrumGluedUniversalAlgebraMap A).right).app (op (U : S.Opens))) ≫
      t.app ((relativeSpectrumOver A).π ⁻¹ᵁ (U : S.Opens))) ≫
    colimit.ι (relativeSpectrumNativeGluingData A).functor U = _
  rw [Spec.map_comp]
  simp only [Category.assoc]
  erw [Scheme.Opens.toSpecΓ_naturality_assoc t
    ((relativeSpectrumOver A).π ⁻¹ᵁ (U : S.Opens))]
  erw [relativeSpectrumGluedUniversalAlgebraMap_toSpecΓ A U]
  erw [morphismRestrict_ι t ((relativeSpectrumOver A).π ⁻¹ᵁ (U : S.Opens)),
    ← Category.assoc,
    pullbackRestrictIsoRestrict_hom_ι (t ≫ (relativeSpectrumOver A).π) (U : S.Opens)]

/-- The explicit point map is a left inverse to pullback of the universal point. -/
theorem relativeSpectrumHomEquiv_left_inv (A : S.QcAlgebraUnder)
    (t : T ⟶ (relativeSpectrumOver A).scheme) :
    relativeSpectrumPointMap A
      (relativeSpectrumPairPullbackMap A t (relativeSpectrumOver A).point) = t := by
  apply Scheme.Cover.hom_ext
    (S.directedAffineCover.pullback₁ (t ≫ (relativeSpectrumOver A).π))
  intro U
  exact (relativeSpectrumPointMap_affine A
    (relativeSpectrumPairPullbackMap A t (relativeSpectrumOver A).point) U).trans
      (relativeSpectrumPointMapAffine_pullback A t U)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit point map determines both the base morphism and the algebra map.
The latter is determined on the affine basis by the Γ–Spec calculation. -/
theorem relativeSpectrumPointMap_injective (A : S.QcAlgebraUnder) :
    Function.Injective (relativeSpectrumPointMap A (T := T)) := by
  rintro ⟨f, α⟩ ⟨g, β⟩ h
  have hfg : f = g :=
    (relativeSpectrumPointMap_toBase A ⟨f, α⟩).symm.trans
      ((congrArg (fun k ↦ k ≫ (relativeSpectrumOver A).π) h).trans
        (relativeSpectrumPointMap_toBase A ⟨g, β⟩))
  subst g
  apply congrArg (Sigma.mk f)
  apply Under.UnderMorphism.ext
  apply InducedCategory.hom_ext
  apply TopCat.Sheaf.hom_ext (B := fun U : S.affineOpens ↦ (U : S.Opens))
    A.obj.right.obj
    ((TopCat.Sheaf.pushforward CommRingCat.{u} f.toShHom.hom.base).obj T.sheaf)
    (by simpa only [Subtype.range_coe] using S.isBasis_affineOpens)
  intro U
  have hU := (relativeSpectrumPointMap_affine A ⟨f, α⟩ U).symm.trans
    ((congrArg (fun k ↦ pullback.fst f (U : S.Opens).ι ≫ k) h).trans
      (relativeSpectrumPointMap_affine A ⟨f, β⟩ U))
  simp only [relativeSpectrumPointMapAffine] at hU
  have hU' := (cancel_epi (pullbackRestrictIsoRestrict f (U : S.Opens)).hom).1 hU
  simp only [← Category.assoc] at hU'
  have hU'' := (cancel_mono
    (colimit.ι (relativeSpectrumNativeGluingData A).functor U)).1 hU'
  have ha := congrArg Scheme.Hom.appTop hU''
  simpa [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Category.assoc] using
    congrArg (fun k ↦ (ΓSpecIso (qcAlgebraSectionRing A U)).inv ≫ k ≫
      (f ⁻¹ᵁ (U : S.Opens)).topIso.hom) ha

/-- Pullback of the universal point is a right inverse to the explicit point map. -/
theorem relativeSpectrumHomEquiv_right_inv (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) :
    relativeSpectrumPairPullbackMap A (relativeSpectrumPointMap A p)
      (relativeSpectrumOver A).point = p := by
  apply relativeSpectrumPointMap_injective A
  exact relativeSpectrumHomEquiv_left_inv A (relativeSpectrumPointMap A p)

/-- Both directions of the hom correspondence have their actual geometric and algebra-map data. -/
def relativeSpectrumHomEquiv (A : S.QcAlgebraUnder) (T : Scheme.{u}) :
    (T ⟶ (relativeSpectrumOver A).scheme) ≃ relativeSpectrumPair A T where
  toFun t := relativeSpectrumPairPullbackMap A t (relativeSpectrumOver A).point
  invFun := relativeSpectrumPointMap A
  left_inv := relativeSpectrumHomEquiv_left_inv A
  right_inv := relativeSpectrumHomEquiv_right_inv A

/-- The inverse hom correspondence is exactly the explicit affine-glued point map. -/
theorem relativeSpectrumHomEquiv_symm_apply (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) :
    (relativeSpectrumHomEquiv A T).symm p = relativeSpectrumPointMap A p := rfl

/-- Representability certified by the explicit affine-glued hom correspondence.
This proof does not invoke the earlier deferred representability instance. -/
theorem relativeSpectrumOver_isRepresentedBy_explicit (A : S.QcAlgebraUnder) :
    (relativeSpectrumFunctor A).IsRepresentedBy (relativeSpectrumOver A).point := by
  refine ⟨?_⟩
  intro T
  exact (relativeSpectrumHomEquiv A T).bijective

/-- The existing glued model, certified using explicit maps in both directions. -/
theorem relativeSpectrumOver_valid_explicit (A : S.QcAlgebraUnder) :
    IsRelativeSpectrumOver (relativeSpectrumOver A) where
  isRepresentedBy := relativeSpectrumOver_isRepresentedBy_explicit A
  realizes := relativeSpectrumRealization_realizes A

set_option backward.isDefEq.respectTransparency false in
/-- An affine morphism with an invertible specified algebra map is identified with
the existing glued relative spectrum by its explicit point map. The proof detects
invertibility on the inverse images of the affine opens of the base. -/
theorem relativeSpectrumPointMap_isIso_of_affine (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) [IsAffineHom p.1] [IsIso p.2] :
    IsIso (relativeSpectrumPointMap A p) := by
  let F := relativeSpectrumPointMap A p
  let P := relativeSpectrumOver A
  haveI : IsRelativeSpectrumOver P := relativeSpectrumOver_valid_explicit A
  haveI : IsAffineHom P.π :=
    isAffineHom_of_realizesRelativeSpectrum A (relativeSpecπ_realizesRelativeSpectrum P)
  haveI : IsIso P.universalMap := P.universalMap_isIso
  have hpoint : relativeSpectrumPairPullbackMap A F P.point = p :=
    relativeSpectrumHomEquiv_right_inv A p
  let q := relativeSpectrumPairPullbackMap A F P.point
  haveI : IsAffineHom (F ≫ P.π) := by
    rw [relativeSpectrumPointMap_toBase]
    infer_instance
  haveI : IsIso q.2 := by
    change IsIso (relativeSpectrumPairPullbackMap A F P.point).2
    rw [hpoint]
    infer_instance
  change (MorphismProperty.isomorphisms Scheme) F
  apply HasAffineProperty.of_iSup_eq_top
    (fun U : S.affineOpens ↦ ⟨P.π ⁻¹ᵁ (U : S.Opens), U.2.preimage P.π⟩)
    (P.π.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))
  intro U
  constructor
  · exact U.2.preimage (F ≫ P.π)
  · haveI : IsIso q.2.right :=
      inferInstanceAs (IsIso ((Under.forget _).map q.2))
    have hqU : IsIso (q.2.right.hom.app (op (U : S.Opens))) := inferInstance
    haveI : IsIso P.universalMap.right :=
      inferInstanceAs (IsIso ((Under.forget _).map P.universalMap))
    haveI : IsIso (P.universalMap.right.hom.app (op (U : S.Opens))) := inferInstance
    change IsIso (P.universalMap.right.hom.app (op (U : S.Opens)) ≫
      F.app (P.π ⁻¹ᵁ (U : S.Opens))) at hqU
    letI := hqU
    haveI : IsIso (F.app (P.π ⁻¹ᵁ (U : S.Opens))) :=
      IsIso.of_isIso_comp_left
        (P.universalMap.right.hom.app (op (U : S.Opens)))
        (F.app (P.π ⁻¹ᵁ (U : S.Opens)))
    haveI : IsIso (F.app ((P.π ⁻¹ᵁ (U : S.Opens)).ι ''ᵁ ⊤)) :=
      Eq.mp (congrArg (fun V : P.scheme.Opens ↦ IsIso (F.app V))
        (P.π ⁻¹ᵁ (U : S.Opens)).ι_image_top.symm)
        (inferInstanceAs (IsIso (F.app (P.π ⁻¹ᵁ (U : S.Opens)))))
    rw [morphismRestrict_appTop]
    infer_instance

end AlgebraicGeometry.Scheme
