module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Operations on Quasi-Affine Scheme Morphisms

This leaf contains standard construction, composition, base-change, and
relative-over-a-base APIs for quasi-affine morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

instance QuasiAffineHom.isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@QuasiAffineHom : MorphismProperty Scheme.{u}) := by
  letI := HasAffineProperty.isLocal_affineProperty (@QuasiAffineHom)
  apply HasAffineProperty.isStableUnderBaseChange
  apply AffineTargetMorphismProperty.IsStableUnderBaseChange.mk
  intro X Y S _ _ f g hg
  letI := hg
  haveI : IsAffineHom f := inferInstance
  haveI : IsAffineHom (pullback.snd f g) := MorphismProperty.pullback_snd f g inferInstance
  exact Scheme.IsQuasiAffine.of_isAffineHom (pullback.snd f g)

/-- A finite coproduct of quasi-affine morphisms is quasi-affine. The
component squares are pullbacks, so the assertion follows by target locality. -/
theorem QuasiAffineHom.sigmaMap {ι : Type v} [Finite ι]
    {X Y : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, QuasiAffineHom (f i)) :
    QuasiAffineHom (Limits.Sigma.map f) := by
  rw [MorphismProperty.iff_of_zeroHypercover_target
    (P := @QuasiAffineHom) (sigmaOpenCover Y)]
  intro i
  have hpb : IsPullback (Sigma.ι X i) (f i) (Limits.Sigma.map f) (Sigma.ι Y i) := by
    apply ((FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct Y))
      (Cofan.mk (∐ X) (Sigma.ι X)) (Discrete.natTrans (fun i ↦ f i.as)) (Limits.Sigma.map f)
      (NatTrans.ext (funext fun ⟨j⟩ => (Limits.Sigma.ι_map f j).symm))
      (.of_discrete _)).mp ⟨coproductIsCoproduct X⟩ ⟨i⟩
  change QuasiAffineHom (pullback.snd (Limits.Sigma.map f) (Sigma.ι Y i))
  rw [← hpb.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @QuasiAffineHom)]
  exact hf i

instance QuasiAffineHom.isStableUnderFiniteCoproducts :
    MorphismProperty.IsStableUnderFiniteCoproducts
      (@QuasiAffineHom : MorphismProperty Scheme.{u}) where
  isStableUnderCoproductsOfShape J :=
    MorphismProperty.IsStableUnderCoproductsOfShape.mk (@QuasiAffineHom) J
      (fun _ _ _ _ f hf ↦ QuasiAffineHom.sigmaMap f hf)

/-- The composite of quasi-affine morphisms is quasi-affine. -/
theorem QuasiAffineHom.comp
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : QuasiAffineHom f) (hg : QuasiAffineHom g) :
    QuasiAffineHom (f ≫ g) := sorry

/-- Quasi-affineness is preserved by arbitrary base change. -/
theorem QuasiAffineHom.baseChange
    {X S S' : Scheme.{u}} {f : X ⟶ S} (g : S' ⟶ S)
    (hf : QuasiAffineHom f) :
    QuasiAffineHom (pullback.snd f g) :=
  MorphismProperty.pullback_snd _ _ hf

/-- A quasi-compact immersion is quasi-affine. -/
theorem IsImmersion.quasiAffineHom_of_quasiCompact
    {X S : Scheme.{u}} {f : X ⟶ S} (hf : IsImmersion f) (hqc : QuasiCompact f) :
    QuasiAffineHom f := by
  letI := hf
  letI := hqc
  intro U
  haveI : CompactSpace (f ⁻¹ᵁ (U : S.Opens)).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (f ∣_ U)
  exact Scheme.IsQuasiAffine.of_isImmersion (f ∣_ U)

/-- From an affine source, quasi-affineness is equivalent to quasi-compactness. -/
theorem quasiAffineHom_iff_quasiCompact_of_isAffine
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] :
    QuasiAffineHom f ↔ QuasiCompact f := by
  refine ⟨QuasiAffineHom.quasiCompact, fun hqc U ↦ ?_⟩
  letI := hqc
  haveI : CompactSpace (f ⁻¹ᵁ (U : S.Opens)).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (f ∣_ U)
  exact Scheme.IsQuasiAffine.of_isImmersion (f ⁻¹ᵁ (U : S.Opens)).ι

/-- A morphism from an affine scheme to a quasi-separated scheme is quasi-affine. -/
theorem quasiAffineHom_of_isAffine_of_quasiSeparated
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [QuasiSeparatedSpace S] :
    QuasiAffineHom f :=
  (quasiAffineHom_iff_quasiCompact_of_isAffine f).mpr inferInstance

/-- A morphism over a base from a quasi-affine morphism to a quasi-separated
morphism is quasi-affine. -/
theorem QuasiAffineHom.of_over_quasiSeparated
    {X Y S : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S} {g : X ⟶ Y}
    (w : g ≫ y = x) (hx : QuasiAffineHom x) (hy : QuasiSeparated y) :
    QuasiAffineHom g := sorry

/-- A morphism from a quasi-affine scheme to a quasi-separated scheme is quasi-affine. -/
theorem Scheme.IsQuasiAffine.quasiAffineHom_of_quasiSeparated
    {X Y : Scheme.{u}} (g : X ⟶ Y) (hX : X.IsQuasiAffine) [QuasiSeparatedSpace Y] :
    QuasiAffineHom g := by
  letI := hX
  haveI : QuasiCompact g := inferInstance
  intro U
  haveI : CompactSpace (g ⁻¹ᵁ (U : Y.Opens)).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (g ∣_ U)
  exact Scheme.IsQuasiAffine.of_isImmersion (g ⁻¹ᵁ (U : Y.Opens)).ι

namespace QuasiAffineHom

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical affine envelope over an affine base. Its scheme is
`Spec Γ(X, ⊤)` and its structure map is induced by `f.appTop`. No effectivity
or existence theorem is used to construct this object. -/
def affineEnvelope {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] : Over S :=
  Over.mk (Spec.map f.appTop ≫ S.isoSpec.inv)

/-- The canonical map into the affine envelope is the actual `toSpecΓ` map. -/
def toAffineEnvelope {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] :
    Over.mk f ⟶ affineEnvelope f :=
  Over.homMk X.toSpecΓ (by
    change X.toSpecΓ ≫ (Spec.map f.appTop ≫ S.isoSpec.inv) = f
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality f]
    simp)

@[simp] theorem toAffineEnvelope_left {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] :
    (toAffineEnvelope f).left = X.toSpecΓ := rfl

instance affineEnvelope_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] :
    IsAffineHom (affineEnvelope f).hom := by
  apply HasAffineProperty.iff_of_isAffine.mpr
  exact inferInstanceAs (IsAffine (Spec Γ(X, ⊤)))

theorem isOpenImmersion_toAffineEnvelope {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    (hf : QuasiAffineHom f) : IsOpenImmersion (toAffineEnvelope f).left := by
  letI := (quasiAffineHom_iff_of_isAffine f).mp hf
  change IsOpenImmersion X.toSpecΓ
  infer_instance

theorem quasiCompact_toAffineEnvelope {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    (hf : QuasiAffineHom f) : QuasiCompact (toAffineEnvelope f).left := by
  letI := (quasiAffineHom_iff_of_isAffine f).mp hf
  change QuasiCompact X.toSpecΓ
  infer_instance

/-- A map over the affine base induces the contravariant map of rings of
global sections, hence a map of the canonical affine envelopes. -/
def affineEnvelopeMap {X Y S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {g : Y ⟶ S}
    (h : Over.mk f ⟶ Over.mk g) : affineEnvelope f ⟶ affineEnvelope g :=
  Over.homMk (Spec.map h.left.appTop) (by
    have hw : h.left ≫ g = f := Over.w h
    change Spec.map h.left.appTop ≫ (Spec.map g.appTop ≫ S.isoSpec.inv) =
      Spec.map f.appTop ≫ S.isoSpec.inv
    rw [← Category.assoc, ← Spec.map_comp, ← Scheme.Hom.comp_appTop, hw])

@[reassoc] theorem toAffineEnvelope_naturality
    {X Y S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {g : Y ⟶ S}
    (h : Over.mk f ⟶ Over.mk g) :
    h ≫ toAffineEnvelope g = toAffineEnvelope f ≫ affineEnvelopeMap h := by
  apply Over.OverMorphism.ext
  exact Scheme.toSpecΓ_naturality h.left

@[simp] theorem affineEnvelopeMap_id {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) :
    affineEnvelopeMap (𝟙 (Over.mk f)) = 𝟙 (affineEnvelope f) := by
  apply Over.OverMorphism.ext
  simp [affineEnvelopeMap, affineEnvelope]

@[simp] theorem affineEnvelopeMap_comp
    {X Y Z S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {g : Y ⟶ S} {k : Z ⟶ S}
    (h : Over.mk f ⟶ Over.mk g) (j : Over.mk g ⟶ Over.mk k) :
    affineEnvelopeMap (h ≫ j) = affineEnvelopeMap h ≫ affineEnvelopeMap j := by
  apply Over.OverMorphism.ext
  simp [affineEnvelopeMap, Spec.map_comp]

/-- Pull back the canonical map into the envelope. This map exists without
flatness and is specified by its two projections. -/
def toPullbackAffineEnvelope {X S S' : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : S' ⟶ S) :
    pullback f g ⟶ pullback (affineEnvelope f).hom g :=
  pullback.lift (pullback.fst f g ≫ X.toSpecΓ) (pullback.snd f g) (by
    have hw : X.toSpecΓ ≫ (affineEnvelope f).hom = f := Over.w (toAffineEnvelope f)
    rw [Category.assoc, hw]
    exact pullback.condition)

@[reassoc (attr := simp)] theorem toPullbackAffineEnvelope_fst
    {X S S' : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (g : S' ⟶ S) :
    toPullbackAffineEnvelope f g ≫ pullback.fst (affineEnvelope f).hom g =
      pullback.fst f g ≫ X.toSpecΓ := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem toPullbackAffineEnvelope_snd
    {X S S' : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (g : S' ⟶ S) :
    toPullbackAffineEnvelope f g ≫ pullback.snd (affineEnvelope f).hom g =
      pullback.snd f g := pullback.lift_snd ..

/-- The canonical comparison from the envelope of a base change to the base
change of the envelope. It is induced by global sections of the preceding
map, rather than selected from the existence of an isomorphism. -/
def affineEnvelopeBaseChangeMap {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) :
    (affineEnvelope (pullback.snd f g)).left ⟶ pullback (affineEnvelope f).hom g :=
  (affineEnvelope (toPullbackAffineEnvelope f g)).hom

@[reassoc] theorem toSpecΓ_affineEnvelopeBaseChangeMap
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) :
    (pullback f g).toSpecΓ ≫ affineEnvelopeBaseChangeMap f g =
      toPullbackAffineEnvelope f g :=
  Over.w (toAffineEnvelope (toPullbackAffineEnvelope f g))

/-- The affine envelope is functorial on the slice over an affine scheme. -/
def affineEnvelopeFunctor (S : Scheme.{u}) [IsAffine S] : Over S ⥤ Over S where
  obj V := affineEnvelope V.hom
  map h := affineEnvelopeMap h
  map_id V := affineEnvelopeMap_id V.hom
  map_comp h j := affineEnvelopeMap_comp h j

/-- The specified base-change comparison respects the map to the new affine base. -/
@[reassoc] theorem affineEnvelopeBaseChangeMap_over
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) :
    affineEnvelopeBaseChangeMap f g ≫ pullback.snd (affineEnvelope f).hom g =
      (affineEnvelope (pullback.snd f g)).hom := by
  change (Spec.map (toPullbackAffineEnvelope f g).appTop ≫
    (pullback (affineEnvelope f).hom g).isoSpec.inv) ≫
      pullback.snd (affineEnvelope f).hom g =
        Spec.map (pullback.snd f g).appTop ≫ S'.isoSpec.inv
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality]
  rw [← Category.assoc, ← Spec.map_comp, ← Scheme.Hom.comp_appTop,
    toPullbackAffineEnvelope_snd]

/-- Flat base change identifies global functions with the tensor pushout.
The two factor calculations use the hom of the existing qcqs comparison. -/
theorem isPushout_appTop_of_flat_quasiAffine
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) [Flat g] (hf : QuasiAffineHom f) :
    IsPushout f.appTop g.appTop (pullback.fst f g).appTop (pullback.snd f g).appTop := by
  letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(S, ⊤) Γ(S', ⊤) := g.appTop.hom.toAlgebra
  let e := Scheme.globalSectionsFlatBaseChangeIso_of_quasiAffine f g hf
  apply (CommRingCat.isPushout_tensorProduct Γ(S, ⊤) Γ(X, ⊤) Γ(S', ⊤)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e
  · exact Category.comp_id _
  · exact Category.comp_id _
  · simp [e, Scheme.globalSectionsFlatBaseChangeIso_of_quasiAffine,
      Scheme.globalSectionsFlatBaseChangeIso, pushoutSection]
    change pushout.inl f.appTop g.appTop ≫ _ = _
    simp only [pushout.map, pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc]
    exact (pullback.fst f g).app_eq_appLE.symm
  · simp [e, Scheme.globalSectionsFlatBaseChangeIso_of_quasiAffine,
      Scheme.globalSectionsFlatBaseChangeIso, pushoutSection]
    change pushout.inr f.appTop g.appTop ≫ _ = _
    simp only [pushout.map, pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc]
    exact (pullback.snd f g).app_eq_appLE.symm


theorem isIso_affineEnvelopeBaseChangeMap
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) [Flat g] (hf : QuasiAffineHom f) :
    IsIso (affineEnvelopeBaseChangeMap f g) := by
  have hX := isPushout_appTop_of_flat_quasiAffine f g hf
  let E := affineEnvelope f
  haveI : IsAffine E.left := inferInstanceAs (IsAffine (Spec Γ(X, ⊤)))
  have hE := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback E.hom g)
  have hw : E.hom.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom = f.appTop := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (Over.w (toAffineEnvelope f))
  have hE' : IsPushout f.appTop g.appTop
      ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ (pullback.fst E.hom g).appTop)
      (pullback.snd E.hom g).appTop := by
    apply hE.of_iso (Iso.refl _) (Scheme.ΓSpecIso Γ(X, ⊤)) (Iso.refl _) (Iso.refl _)
    · simpa using hw
    · simp
    · simp
    · simp
  have heq : (toPullbackAffineEnvelope f g).appTop =
      (hE'.isoIsPushout _ _ hX).hom := by
    apply hE'.hom_ext
    · rw [hE'.inl_isoIsPushout_hom]
      rw [Category.assoc, ← Scheme.Hom.comp_appTop,
        toPullbackAffineEnvelope_fst, Scheme.Hom.comp_appTop,
        Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
    · rw [hE'.inr_isoIsPushout_hom, ← Scheme.Hom.comp_appTop,
        toPullbackAffineEnvelope_snd]
  haveI : IsIso (toPullbackAffineEnvelope f g).appTop := by
    rw [heq]
    infer_instance
  change IsIso (Spec.map (toPullbackAffineEnvelope f g).appTop ≫
    (pullback E.hom g).isoSpec.inv)
  infer_instance

/-- Flat base change for the envelope, in the slice over the new base.
The inverse belongs to the canonical comparison, rather than to an arbitrary
isomorphism or a chosen effective descent object. -/
def affineEnvelopeBaseChangeIso
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) [Flat g] (hf : QuasiAffineHom f) :
    affineEnvelope (pullback.snd f g) ≅ (Over.pullback g).obj (affineEnvelope f) := by
  letI := isIso_affineEnvelopeBaseChangeMap f g hf
  exact Over.isoMk (asIso (affineEnvelopeBaseChangeMap f g))
    (affineEnvelopeBaseChangeMap_over f g)

@[simp] theorem affineEnvelopeBaseChangeIso_hom_left
    {X S S' : Scheme.{u}} [IsAffine S] [IsAffine S']
    (f : X ⟶ S) (g : S' ⟶ S) [Flat g] (hf : QuasiAffineHom f) :
    (affineEnvelopeBaseChangeIso f g hf).hom.left = affineEnvelopeBaseChangeMap f g := rfl

/-- Maps from the envelope to an affine scheme are determined on the original scheme. -/
theorem affineEnvelope_hom_ext {X S Y : Scheme.{u}} [IsAffine S] [IsAffine Y]
    (f : X ⟶ S) {a b : (affineEnvelope f).left ⟶ Y}
    (h : (toAffineEnvelope f).left ≫ a = (toAffineEnvelope f).left ≫ b) : a = b := by
  apply ext_of_isAffine
  have hh := congrArg Scheme.Hom.appTop h
  change a.appTop ≫ X.toSpecΓ.appTop = b.appTop ≫ X.toSpecΓ.appTop at hh
  rw [Scheme.toSpecΓ_appTop] at hh
  exact (cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom).mp hh

/-- Pulling back the unit of the envelope is the unit followed by the specified
flat base-change comparison. -/
theorem toAffineEnvelope_baseChange {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (f : X ⟶ S) (g : T ⟶ S) [Flat g] (hf : QuasiAffineHom f) :
    (Over.pullback g).map (toAffineEnvelope f) =
      toAffineEnvelope (pullback.snd f g) ≫ (affineEnvelopeBaseChangeIso f g hf).hom := by
  apply Over.OverMorphism.ext
  change ((Over.pullback g).map (toAffineEnvelope f)).left =
    (pullback f g).toSpecΓ ≫ affineEnvelopeBaseChangeMap f g
  rw [toSpecΓ_affineEnvelopeBaseChangeMap]
  rfl

/-- On a flat affine test scheme, the pulled-back unit still detects maps to
affine schemes, by the canonical base-change comparison. -/
theorem pullback_toAffineEnvelope_hom_ext
    {X S T Y : Scheme.{u}} [IsAffine S] [IsAffine T] [IsAffine Y]
    (f : X ⟶ S) (g : T ⟶ S) [Flat g] (hf : QuasiAffineHom f)
    {a b : ((Over.pullback g).obj (affineEnvelope f)).left ⟶ Y}
    (h : ((Over.pullback g).map (toAffineEnvelope f)).left ≫ a =
      ((Over.pullback g).map (toAffineEnvelope f)).left ≫ b) : a = b := by
  rw [toAffineEnvelope_baseChange f g hf] at h
  apply (cancel_epi (affineEnvelopeBaseChangeIso f g hf).hom.left).mp
  apply affineEnvelope_hom_ext (pullback.snd f g)
  exact h

end

end QuasiAffineHom

end AlgebraicGeometry
