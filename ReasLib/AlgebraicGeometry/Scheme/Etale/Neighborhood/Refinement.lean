module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Two étale neighborhoods of a point admit a common refining neighborhood with
morphisms to both. -/
theorem exists_commonRefinement {S : Scheme.{u}} {s : S}
    (U₁ U₂ : EtaleNeighborhood S s) :
    ∃ U : EtaleNeighborhood S s, Nonempty (Hom U U₁ × Hom U U₂) := by
  let f : U₁.toEtale.left ⟶ S := U₁.toEtale.hom
  let g : U₂.toEtale.left ⟶ S := U₂.toEtale.hom
  letI : Etale f := U₁.toEtale.prop
  letI : Etale g := U₂.toEtale.prop
  obtain ⟨p, hp₁, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := g) U₁.point U₂.point (U₁.map_point.trans U₂.map_point.symm)
  let V := EtaleNeighborhood.of (Scheme.Etale.mk (pullback.fst f g ≫ f)) p
    (by change f (pullback.fst f g p) = s; rw [hp₁]; exact U₁.map_point)
  exact ⟨V, ⟨Hom.of (MorphismProperty.Over.homMk (pullback.fst f g) rfl) hp₁,
    Hom.of (MorphismProperty.Over.homMk (pullback.snd f g) pullback.condition.symm) hp₂⟩⟩

/-- Equality of transported residue maps means that the two morphisms agree
on the specified residue-field-valued point. -/
theorem fromSpecResidueField_comp_eq_of_residueFieldMap_eq
    {X Y : Scheme.{u}} (f g : X ⟶ Y) (x : X) (y : Y)
    (hf : f x = y) (hg : g x = y)
    (hκ : (Y.residueFieldCongr hf).inv ≫ f.residueFieldMap x =
      (Y.residueFieldCongr hg).inv ≫ g.residueFieldMap x) :
    X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g := by
  have hf' : Spec.map ((Y.residueFieldCongr hf).inv ≫ f.residueFieldMap x) ≫
      Y.fromSpecResidueField y = X.fromSpecResidueField x ≫ f := by
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
      Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hg' : Spec.map ((Y.residueFieldCongr hg).inv ≫ g.residueFieldMap x) ≫
      Y.fromSpecResidueField y = X.fromSpecResidueField x ≫ g := by
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
      Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [← hf', ← hg', hκ]

/-- The equalizing refinement is an actual open subscheme over the source:
it is the base change of the étale target's open diagonal. -/
theorem exists_equalizingOpenRefinement_of_residueFieldMap_eq
    {S : Scheme.{u}} {s : S} {U U' : EtaleNeighborhood S s}
    (h₁ h₂ : Hom U U')
    (hκ : (Scheme.residueFieldCongr h₁.map_point).inv ≫
      Scheme.Hom.residueFieldMap h₁.toEtaleHom.left U.point =
      (Scheme.residueFieldCongr h₂.map_point).inv ≫
        Scheme.Hom.residueFieldMap h₂.toEtaleHom.left U.point) :
    ∃ (V : EtaleNeighborhood S s) (h : Hom V U),
      IsOpenImmersion h.toEtaleHom.left ∧ h ≫ h₁ = h ≫ h₂ := by
  let f : U'.toEtale.left ⟶ S := U'.toEtale.hom
  let a := h₁.toEtaleHom.left
  let b := h₂.toEtaleHom.left
  letI : Etale f := U'.toEtale.prop
  letI : Etale U.toEtale.hom := U.toEtale.prop
  let pair : U.toEtale.left ⟶ pullback f f :=
    pullback.lift a b (h₁.toEtaleHom.w.trans h₂.toEtaleHom.w.symm)
  let d := pullback.diagonal f
  let q : pullback d pair ⟶ U.toEtale.left := pullback.snd d pair
  have heq : U.toEtale.left.fromSpecResidueField U.point ≫ a =
      U.toEtale.left.fromSpecResidueField U.point ≫ b :=
    fromSpecResidueField_comp_eq_of_residueFieldMap_eq a b U.point U'.point
      h₁.map_point h₂.map_point hκ
  let t : Spec (U.toEtale.left.residueField U.point) ⟶ pullback d pair :=
    pullback.lift (U.toEtale.left.fromSpecResidueField U.point ≫ a)
      (U.toEtale.left.fromSpecResidueField U.point) (by
        apply pullback.hom_ext <;> simp [d, pair, Category.assoc, heq])
  let p := t (default : Spec (U.toEtale.left.residueField U.point))
  have hp : q p = U.point := by
    have htq : t ≫ q = U.toEtale.left.fromSpecResidueField U.point :=
      pullback.lift_snd _ _ _
    exact (congrArg (fun k => k default) htq).trans
      (Scheme.fromSpecResidueField_apply _ _)
  let V := EtaleNeighborhood.of (Scheme.Etale.mk (q ≫ U.toEtale.hom)) p
    (by change U.toEtale.hom (q p) = s; rw [hp]; exact U.map_point)
  let h : Hom V U := Hom.of (MorphismProperty.Over.homMk q rfl) hp
  refine ⟨V, h, ?_, ?_⟩
  · change IsOpenImmersion q
    infer_instance
  · apply Subtype.ext
    apply MorphismProperty.Over.Hom.ext
    change q ≫ a = q ≫ b
    have hc := pullback.condition (f := d) (g := pair)
    have hc₁ := congrArg (fun k => k ≫ pullback.fst f f) hc
    have hc₂ := congrArg (fun k => k ≫ pullback.snd f f) hc
    simp only [Category.assoc, d, pair, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id, pullback.lift_fst, pullback.lift_snd] at hc₁ hc₂
    exact hc₁.symm.trans hc₂

/-- A lift of the specified residue-field point forces the residue extension
at its image to be trivial. This uses injectivity of maps out of a field. -/
theorem residueFieldMap_isIso_of_residueField_lift
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (t : Spec (.of (Y.residueField y)) ⟶ X)
    (ht : t ≫ f = Y.fromSpecResidueField y) :
    IsIso (f.residueFieldMap (t (closedPoint (Y.residueField y)))) := by
  let j : Spec (.of (Y.residueField y)) ⟶ Y :=
    (Scheme.SpecToEquivOfField (Y.residueField y) Y).symm ⟨y, 𝟙 _⟩
  have hj : j = Y.fromSpecResidueField y := by
    change Spec.map (𝟙 (Y.residueField y)) ≫ Y.fromSpecResidueField y = _
    rw [Spec.map_id, Category.id_comp]
  have hid : IsIso (Y.descResidueField (Scheme.stalkClosedPointTo j)) := by
    have he := (Scheme.SpecToEquivOfField (Y.residueField y) Y).apply_symm_apply
      ⟨y, 𝟙 (Y.residueField y)⟩
    change (Scheme.SpecToEquivOfField (Y.residueField y) Y) j = _ at he
    obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp he
    change Y.descResidueField (Scheme.stalkClosedPointTo j) =
      (Y.residueFieldCongr e).hom ≫ 𝟙 _ at he
    rw [he]
    infer_instance
  let a := f.residueFieldMap (t (closedPoint (Y.residueField y)))
  let b := X.descResidueField (Scheme.stalkClosedPointTo t)
  have hdesc : IsIso (Y.descResidueField (Scheme.stalkClosedPointTo (t ≫ f))) :=
    (congrArg (fun m : Spec (.of (Y.residueField y)) ⟶ Y =>
      IsIso (Y.descResidueField (Scheme.stalkClosedPointTo m)))
        (ht.trans hj.symm)).mpr hid
  have hab : IsIso (a ≫ b) := by
    change IsIso (f.residueFieldMap _ ≫ X.descResidueField (Scheme.stalkClosedPointTo t))
    rw [← Scheme.descResidueField_stalkClosedPointTo_comp]
    exact hdesc
  letI : Mono b := ConcreteCategory.mono_of_injective b b.hom.injective
  obtain ⟨c, hc, hc'⟩ := hab.out
  change IsIso a
  refine ⟨⟨b ≫ c, ?_, ?_⟩⟩
  · simpa only [Category.assoc] using hc
  · apply (cancel_mono b).1
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
      congrArg (fun k => b ≫ k) hc'

/-- Parallel morphisms of étale neighborhoods that induce the same transported
residue-field map become equal after a further refinement. -/
theorem exists_equalizingRefinement_of_residueFieldMap_eq
    {S : Scheme.{u}} {s : S} {U U' : EtaleNeighborhood S s}
    (h₁ h₂ : Hom U U')
    (hκ : (Scheme.residueFieldCongr h₁.map_point).inv ≫
      Scheme.Hom.residueFieldMap h₁.toEtaleHom.left U.point =
      (Scheme.residueFieldCongr h₂.map_point).inv ≫
        Scheme.Hom.residueFieldMap h₂.toEtaleHom.left U.point) :
    ∃ (U'' : EtaleNeighborhood S s) (h : Hom U'' U), h ≫ h₁ = h ≫ h₂ := by
  obtain ⟨V, h, _, heq⟩ := exists_equalizingOpenRefinement_of_residueFieldMap_eq h₁ h₂ hκ
  exact ⟨V, h, heq⟩

end AlgebraicGeometry.Scheme.EtaleNeighborhood
