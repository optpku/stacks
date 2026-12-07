module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.BaseChange
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# The scheme glued from finite locally constant affine algebras

The actual affine spectra and restriction maps form native relative gluing data over the
directed affine-open cover. Their cartesian squares come from the explicit algebra
base-change inverse. The resulting scheme and structure morphism are concrete gluing data.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteLocallyConstant

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [Sheaf.IsFiniteLocallyConstant F]

/-- A base affine open regarded as its actual object of the small étale site. -/
abbrev affineOpenEtale (U : X.affineOpens) : X.Etale :=
  Scheme.Etale.mk (U : X.Opens).ι

instance affineOpenEtale_isAffine (U : X.affineOpens) : IsAffine (affineOpenEtale U).left :=
  U.property

/-- Inclusion of base affine opens is the corresponding actual map of étale objects. -/
def affineOpenEtaleMap {U V : X.affineOpens} (h : U ≤ V) : affineOpenEtale U ⟶ affineOpenEtale V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the same affine étale object is the identity on its representing scheme. -/
theorem affineRestrictionMap_id (U : X.Etale) [IsAffine U.left] :
    affineRestrictionMap F (𝟙 U) = 𝟙 (affineRepresentation F U) := by
  have hid : affineRestrict F (𝟙 U) = RingHom.id _ := by
    apply RingHom.ext
    intro a
    have hr :
        Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X) (𝟙 U)
          (affineInvariantsToFunctions F U a) = affineInvariantsToFunctions F U a := by
      apply Subtype.ext
      funext j
      rcases j with ⟨T, x⟩
      change (affineInvariantsToFunctions F U a).val
        ⟨op (Over.mk (T.unop.hom ≫ 𝟙 U)), x⟩ = _
      rw [Category.comp_id]
      simp only [Over.mk, ← CostructuredArrow.eq_mk, op_unop]
    change affineFunctionsToInvariants F U
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X) (𝟙 U)
        (affineInvariantsToFunctions F U a)) = a
    rw [hr]
    exact (affineFunctionEquiv F U).symm_apply_apply a
  dsimp only [affineRestrictionMap]
  rw [hid]
  exact Spec.map_id _

/-- The concrete descended affine spectra glue along the implemented restriction maps. -/
def representationGluingData : X.directedAffineCover.RelativeGluingData where
  functor :=
    { obj := fun U : X.affineOpens ↦ affineRepresentation F (affineOpenEtale U)
      map := fun {U V : X.affineOpens} h ↦ affineRestrictionMap F (affineOpenEtaleMap (leOfHom h))
      map_id := by
        intro U
        change X.affineOpens at U
        have h : affineOpenEtaleMap (le_refl U) = 𝟙 (affineOpenEtale U) := by
          apply MorphismProperty.Over.Hom.ext
          exact X.homOfLE_rfl (U : X.Opens)
        change affineRestrictionMap F (affineOpenEtaleMap (le_refl U)) = _
        rw [h, affineRestrictionMap_id]
      map_comp := by
        intro U V W f g
        have h : affineOpenEtaleMap (leOfHom (f ≫ g)) =
            affineOpenEtaleMap (leOfHom f) ≫ affineOpenEtaleMap (leOfHom g) := by
          apply MorphismProperty.Over.Hom.ext
          exact (X.homOfLE_homOfLE (leOfHom f) (leOfHom g)).symm
        have hr : affineRestrict F (affineOpenEtaleMap (leOfHom (f ≫ g))) =
            (affineRestrict F (affineOpenEtaleMap (leOfHom f))).comp
              (affineRestrict F (affineOpenEtaleMap (leOfHom g))) := by
          rw [h]
          apply RingHom.ext
          intro a
          change affineFunctionsToInvariants F _
            (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
              (SmallStandardTopology.commStructureSheaf .etale X) _
              (affineInvariantsToFunctions F _ a)) =
            affineFunctionsToInvariants F _
              (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
                (SmallStandardTopology.commStructureSheaf .etale X) _
                (affineInvariantsToFunctions F _ (affineFunctionsToInvariants F _
                  (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
                    (SmallStandardTopology.commStructureSheaf .etale X) _
                    (affineInvariantsToFunctions F _ a)))))
          rw [show ∀ b : localFunctionAlgebra F (affineOpenEtale V),
            affineInvariantsToFunctions F _ (affineFunctionsToInvariants F _ b) = b from
              fun b ↦ (affineFunctionEquiv F _).apply_symm_apply b]
          rw [baseChange_restrictAlong_comp]
        change Spec.map (CommRingCat.ofHom _) = _
        rw [hr, CommRingCat.ofHom_comp, Spec.map_comp]
        rfl }
  natTrans :=
    { app := fun U : X.affineOpens ↦ affineRepresentationMap F (affineOpenEtale U)
      naturality := by
        intro U V h
        exact (affineRestriction_isPullback F (affineOpenEtaleMap (leOfHom h))).w }
  equifibered := fun {U V : X.affineOpens} h ↦
    affineRestriction_isPullback F (affineOpenEtaleMap (leOfHom h))

/-- The actual global scheme obtained by native relative gluing of the affine descended spectra. -/
abbrev representation : Scheme.{u} := (representationGluingData F).glued

/-- The global structure morphism is the native glued morphism to the base. -/
def representationMap : representation F ⟶ X := (representationGluingData F).toBase

/-- Each affine representing scheme is an actual open chart of the global scheme. -/
def representationChart (U : X.affineOpens) :
    affineRepresentation F (affineOpenEtale U) ⟶ representation F :=
  colimit.ι (representationGluingData F).functor U

/-- The inverse-image affine chart isomorphism comes from native open gluing in both directions. -/
def representationLocalIso (U : X.affineOpens) :
    ((representationMap F) ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      affineRepresentation F (affineOpenEtale U) :=
  (representation F).isoOfEq
      (by
        have h := (representationGluingData F).toBase_preimage_eq_opensRange_ι U
        change (representationMap F) ⁻¹ᵁ (U : X.Opens).ι.opensRange = _ at h
        rw [Scheme.Opens.opensRange_ι] at h
        exact h) ≪≫
    (colimit.ι (representationGluingData F).functor U).isoOpensRange.symm

/-- The actual local inverse-image isomorphisms supply affineness of the global structure map. -/
instance representationMap_isAffineHom : IsAffineHom (representationMap F) where
  isAffine_preimage U hU :=
    letI : IsAffine (affineOpenEtale (X := X) ⟨U, hU⟩).left := hU
    letI : IsAffine (affineRepresentation F (affineOpenEtale ⟨U, hU⟩)) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (affineAlgebra (F := F) (affineOpenEtale ⟨U, hU⟩)))))
    letI := (representationLocalIso F ⟨U, hU⟩).isIso_hom
    IsAffine.of_isIso (representationLocalIso F ⟨U, hU⟩).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The actual global morphism is finite, as are its descended affine charts. -/
instance representationMap_isFinite : IsFinite (representationMap F) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) X.directedAffineCover
  intro U
  change IsFinite
    (pullback.snd (representationGluingData F).toBase (X.directedAffineCover.f U))
  rw [← ((representationGluingData F).isPullback_natTrans_ι_toBase U).flip.isoPullback_inv_snd]
  refine MorphismProperty.comp_mem (@IsFinite) _ _ (by infer_instance) ?_
  exact affineRepresentationMap_isFinite F (affineOpenEtale (show X.affineOpens from U))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The actual global morphism is étale, as are its descended affine charts. -/
instance representationMap_etale : Etale (representationMap F) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @Etale) X.directedAffineCover
  intro U
  change Etale
    (pullback.snd (representationGluingData F).toBase (X.directedAffineCover.f U))
  rw [← ((representationGluingData F).isPullback_natTrans_ι_toBase U).flip.isoPullback_inv_snd]
  refine MorphismProperty.comp_mem (@Etale) _ _ (by infer_instance) ?_
  exact affineRepresentationMap_etale F (affineOpenEtale (show X.affineOpens from U))

/-- The finite étale object constructed from the supplied locally constant sheaf. -/
def finiteEtaleRepresentation : FiniteEtale X :=
  MorphismProperty.Over.mk ⊤ (representationMap F) ⟨inferInstance, inferInstance⟩

/-- The constructed global scheme as an object of the original small étale site. -/
def representationEtale : X.Etale := Scheme.Etale.mk (representationMap F)

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
