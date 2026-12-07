module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiLocalConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import Mathlib.Data.List.TFAE

/-!
# Locality of quasi-affine morphisms of algebraic spaces

Quasi-affineness is equivalent to representable quasi-affineness and can be tested
on a surjective étale scheme atlas or a Zariski covering of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QuasiAffine

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- There is a surjective étale morphism from a scheme to `Y` along which every
pullback of `f` is quasi-affine. -/
abbrev existsEtaleOnTarget : Prop :=
  Locality.Criteria.existsEtaleOnTarget (@QuasiAffine S) f

/-- `existsEtaleOnTarget f` is the existence of a surjective étale scheme atlas
of `Y` along which the projection `V ×_Y X ⟶ V` is quasi-affine. -/
theorem existsEtaleOnTarget_iff : existsEtaleOnTarget f ↔
    ∃ (V : Over S) (ψ : ofOver V ⟶ Y),
      Etale ψ ∧ Surjective ψ ∧
        ∀ (P : AlgebraicSpace S) (pV : P ⟶ ofOver V) (pX : P ⟶ X),
          IsPullback pV pX ψ f → QuasiAffine pV := Iff.rfl

namespace existsEtaleOnTarget

/-- A surjective étale scheme atlas of `Y` with quasi-affine pullback
projections of `f` witnesses `existsEtaleOnTarget f`. -/
theorem of {V : Over S} (ψ : ofOver V ⟶ Y) [Etale ψ] [Surjective ψ]
    (h : ∀ {P : AlgebraicSpace S} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
      IsPullback pV pX ψ f → QuasiAffine pV) : existsEtaleOnTarget f :=
  ⟨V, ψ, inferInstance, inferInstance, h⟩

/-- `existsEtaleOnTarget f` supplies a surjective étale scheme atlas of `Y`
along which pullback projections of `f` are quasi-affine. -/
theorem spec (h : existsEtaleOnTarget f) :
    ∃ (V : Over S) (ψ : ofOver V ⟶ Y),
      Etale ψ ∧ Surjective ψ ∧
        ∀ {P : AlgebraicSpace S} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
          IsPullback pV pX ψ f → QuasiAffine pV := h

end existsEtaleOnTarget

/-- There is a Zariski covering of `Y` along which every inverse-image
projection of `f` is quasi-affine. -/
abbrev existsZariskiCover : Prop :=
  Locality.Criteria.existsZariskiCoverOnTarget.{u, u} (@QuasiAffine S) f

/-- `existsZariskiCover f` is the existence of a Zariski covering of `Y` whose
inverse images under `f` map quasi-affinely to the covering opens. -/
theorem existsZariskiCover_iff : existsZariskiCover f ↔
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i (P : AlgebraicSpace S) (pYi : P ⟶ 𝒰.X i) (pX : P ⟶ X),
        IsPullback pYi pX (𝒰.f i) f → QuasiAffine pYi := Iff.rfl

namespace existsZariskiCover

/-- A Zariski covering of `Y` with quasi-affine inverse-image projections of
`f` witnesses `existsZariskiCover f`. -/
theorem of (𝒰 : ZariskiCover.{u, u} Y)
    (h : ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
      IsPullback pYi pX (𝒰.f i) f → QuasiAffine pYi) :
    existsZariskiCover f := ⟨𝒰, h⟩

/-- `existsZariskiCover f` supplies a Zariski covering of `Y` whose inverse
images under `f` map quasi-affinely to the covering opens. -/
theorem spec (h : existsZariskiCover f) :
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
        IsPullback pYi pX (𝒰.f i) f → QuasiAffine pYi := h

end existsZariskiCover

/-- The functor of points, used only to transport pullback proofs. -/
private def pointsFunctor (S : Scheme.{u}) :
    AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) where
  obj W := W.functorOfPoints
  map g := g

private instance pointsFunctor_full (S : Scheme.{u}) : (pointsFunctor S).Full where
  map_surjective g := ⟨g, rfl⟩

private instance pointsFunctor_faithful (S : Scheme.{u}) : (pointsFunctor S).Faithful where
  map_injective h := h

/-- Quasi-affine morphisms have scheme-valued pullbacks along all schemes.
Affine charts suffice, since being a scheme is Zariski local. -/
private theorem scheme_pullbacks (hf : QuasiAffine f) :
    Locality.Criteria.forallSchemeObject (@IsScheme S) f := by
  have hlocal := Locality.Criteria.relativeObject_tfae (@IsScheme S)
    (fun W 𝒰 h ↦ @IsScheme.of_zariskiCover S W 𝒰 h)
    (fun g hg h ↦ @IsScheme.of_relativelyRepresentable S _ _ g hg h) f
  apply (hlocal.out 2 0).mp
  intro Z hZ W g pZ pX sq
  obtain ⟨T, ⟨e⟩, hT⟩ := (QuasiAffine.pullback_isQuasiAffine (self := hf) sq).exists_iso
  exact ⟨T, ⟨e⟩⟩

/-- Compare the affine-object definition with the representable scheme property.
The relative representability is proved from scheme-valued pullbacks, not assumed. -/
private theorem presheaf_comparison :
    QuasiAffine f ↔
      (over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf f := by
  constructor
  · intro hf
    have hscheme : Locality.Criteria.forallSchemeObject (@IsScheme S) f :=
      scheme_pullbacks f hf
    have hrep : yoneda.relativelyRepresentable f := by
      intro Z g
      obtain ⟨T, ⟨e⟩⟩ := (hscheme (pullbackAlongScheme.isPullback f g).flip).exists_scheme
      let e' : (pullbackAlongScheme f g).functorOfPoints ≅ yoneda.obj T :=
        { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id,
          inv_hom_id := e.inv_hom_id }
      let p : T ⟶ Z := yoneda.preimage (e'.inv ≫ pullbackAlongScheme.snd f g)
      refine ⟨T, p, e'.inv ≫ pullbackAlongScheme.fst f g, ?_⟩
      have sq := IsPullback.of_hasPullback (C := (Over S)ᵒᵖ ⥤ Type u)
        (f : X.functorOfPoints ⟶ Y.functorOfPoints) g
      exact sq.of_iso' e'.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rfl) (by dsimp only [p]; rw [yoneda.map_preimage]; rfl)
        (by simp) (by simp)
    apply (quasiAffineHom_presheaf_iff_isQuasiAffine hrep).mpr
    intro Z hZ g
    have sq : IsPullback (C := AlgebraicSpace S) (hrep.fst g : ofOver (hrep.pullback g) ⟶ X)
        (ofOverMap (hrep.snd g)) f g := by
      apply IsPullback.of_map (pointsFunctor S) (hrep.w g)
      exact hrep.isPullback g
    have h := QuasiAffine.pullback_isQuasiAffine (self := hf) sq.flip
    exact (isQuasiAffine_ofOver_iff _).mp h
  · intro hf
    refine ⟨?_⟩
    intro Z hZ W g pZ pX sq
    have sq' : IsPullback (C := AlgebraicSpace S) (hf.rep.fst g : ofOver (hf.rep.pullback g) ⟶ X)
        (ofOverMap (hf.rep.snd g)) f g := by
      apply IsPullback.of_map (pointsFunctor S) (hf.rep.w g)
      exact hf.rep.isPullback g
    let e := sq.flip.isoIsPullback X (ofOver Z) sq'
    have hT := (quasiAffineHom_presheaf_iff_isQuasiAffine hf.rep).mp hf g
    exact ⟨hf.rep.pullback g, ⟨{
      hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id,
      inv_hom_id := e.inv_hom_id }⟩, hT⟩

/-- For a morphism `f : X ⟶ Y` of algebraic spaces over a scheme
`S`, the following are equivalent: `f` is representable and quasi-affine;
`QuasiAffine f`; some scheme `V` with a surjective étale morphism `V ⟶ Y` has
`V ×_Y X ⟶ V` quasi-affine; and some Zariski covering `Y = ⋃ Yᵢ` has each
inverse-image morphism `f⁻¹(Yᵢ) ⟶ Yᵢ` quasi-affine. -/
theorem tfae :
    List.TFAE [(over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf f,
      QuasiAffine f, existsEtaleOnTarget f, existsZariskiCover f] := by
  letI : MorphismProperty.IsLocalAtTarget
      (@QuasiAffine S : MorphismProperty (AlgebraicSpace S)) (@etalePrecoverage S) :=
    Locality.Criteria.isLocalAtTarget_of_etaleCoverings (@QuasiAffine S)
      (fpqcPrecoverage S) (fun 𝒰 ↦
        (ofArrows_mem_fpqcPrecoverage_iff 𝒰.f).mpr
          (fpqcCovering_of_mem_etalePrecoverage 𝒰.mem₀))
  exact Locality.Criteria.targetLocal_withComparison_tfae.{u, u}
    (@QuasiAffine S) f _ (presheaf_comparison f).symm

/-- A morphism of algebraic spaces is quasi-affine iff it is representable and
quasi-affine on scheme-valued base changes. -/
theorem iff_over_presheaf :
    QuasiAffine f ↔
      (over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf f :=
  (tfae f).out 1 0

/-- A morphism of algebraic spaces is quasi-affine iff some surjective étale
scheme atlas of the target has quasi-affine pullback projection. -/
theorem iff_existsEtaleOnTarget : QuasiAffine f ↔ existsEtaleOnTarget f :=
  (tfae f).out 1 2

/-- A morphism of algebraic spaces is quasi-affine iff some Zariski covering of
the target has quasi-affine inverse images under `f`. -/
theorem iff_existsZariskiCover : QuasiAffine f ↔ existsZariskiCover f := (tfae f).out 1 3

/-- A quasi-affine morphism of algebraic spaces is relatively representable. -/
theorem relativelyRepresentable [QuasiAffine f] :
    yoneda.relativelyRepresentable f := ((iff_over_presheaf f).mp inferInstance).rep

end QuasiAffine

end AlgebraicGeometry.AlgebraicSpace
