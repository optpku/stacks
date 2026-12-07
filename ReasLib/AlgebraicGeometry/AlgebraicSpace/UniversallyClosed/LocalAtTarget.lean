module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback

/-!
# Local tests for universally closed morphisms of algebraic spaces

Universally closed morphisms of algebraic spaces may be tested on scheme-valued
and affine base change by closed projections, on a surjective étale scheme atlas
of the target, and on a Zariski covering of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Closed

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The projection of every scheme-valued base change of `f` is a closed map on
points.  This facade keeps the presentation-independent pullback shape used by
the chapter statements; the generic owner is `forallSchemeIsPullback`. -/
abbrev forallScheme : Prop :=
  Locality.Criteria.forallSchemeIsPullback (@Closed S) f

/-- `forallScheme f` means every scheme-valued pullback projection of `f` is a
closed morphism. -/
theorem forallScheme_iff : forallScheme f ↔
    ∀ (Z : Over S) (P : AlgebraicSpace S) (g : ofOver Z ⟶ Y)
      (pZ : P ⟶ ofOver Z) (pX : P ⟶ X),
      IsPullback pZ pX g f → Closed pZ := by
  constructor
  · intro h Z P g pZ pX sq
    exact h sq
  · intro h Z P g pZ pX sq
    exact h Z P g pZ pX sq

namespace forallScheme

/-- A universal scheme-valued pullback condition witnesses `forallScheme f`. -/
theorem of (h : ∀ {Z : Over S} {P : AlgebraicSpace S} {g : ofOver Z ⟶ Y}
    {pZ : P ⟶ ofOver Z} {pX : P ⟶ X},
    IsPullback pZ pX g f → Closed pZ) : forallScheme f := h

/-- Under `forallScheme f`, the test-leg of any scheme-valued pullback of `f` is
closed. -/
theorem spec (h : forallScheme f) {Z : Over S} {P : AlgebraicSpace S}
    {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X}
    (sq : IsPullback pZ pX g f) : Closed pZ := h sq

end forallScheme

/-- The projection of every affine-scheme-valued base change of `f` is a closed
map on points. -/
abbrev forallAffine : Prop :=
  Locality.Criteria.forallAffineIsPullback (@Closed S) f

/-- `forallAffine f` means every affine-scheme-valued pullback projection of `f`
is a closed morphism. -/
theorem forallAffine_iff : forallAffine f ↔
    ∀ (Z : Over S) [IsAffine Z.left] (P : AlgebraicSpace S) (g : ofOver Z ⟶ Y)
      (pZ : P ⟶ ofOver Z) (pX : P ⟶ X),
      IsPullback pZ pX g f → Closed pZ := by
  constructor
  · intro h Z hZ P g pZ pX sq
    exact h sq
  · intro h Z hZ P g pZ pX sq
    exact h Z P g pZ pX sq

namespace forallAffine

/-- A universal affine-scheme-valued pullback condition witnesses
`forallAffine f`. -/
theorem of (h : ∀ {Z : Over S} [IsAffine Z.left] {P : AlgebraicSpace S}
    {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X},
    IsPullback pZ pX g f → Closed pZ) : forallAffine f := h

/-- Under `forallAffine f`, the test-leg of any affine-scheme-valued pullback of
`f` is closed. -/
theorem spec (h : forallAffine f) {Z : Over S} [IsAffine Z.left]
    {P : AlgebraicSpace S} {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X}
    (sq : IsPullback pZ pX g f) : Closed pZ := h sq

end forallAffine

end Closed

namespace UniversallyClosed

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- There is a surjective étale morphism from a scheme to `Y` along which every
pullback of `f` is universally closed. -/
abbrev existsEtaleOnTarget : Prop :=
  Locality.Criteria.existsEtaleOnTarget (@UniversallyClosed S) f

/-- `existsEtaleOnTarget f` is the existence of a surjective étale scheme atlas
of `Y` along which pullbacks of `f` are universally closed. -/
theorem existsEtaleOnTarget_iff : existsEtaleOnTarget f ↔
    ∃ (V : Over S) (ψ : ofOver V ⟶ Y),
      Etale ψ ∧ Surjective ψ ∧
        ∀ (P : AlgebraicSpace S) (pV : P ⟶ ofOver V) (pX : P ⟶ X),
          IsPullback pV pX ψ f → UniversallyClosed pV := by
  constructor
  · rintro ⟨V, ψ, hE, hS, h⟩
    exact ⟨V, ψ, hE, hS, fun P pV pX sq => h sq⟩
  · rintro ⟨V, ψ, hE, hS, h⟩
    exact ⟨V, ψ, hE, hS, fun {P} {pV} {pX} sq => h P pV pX sq⟩

namespace existsEtaleOnTarget

/-- A surjective étale scheme atlas of `Y` with universally closed pullbacks of
`f` witnesses `existsEtaleOnTarget f`. -/
theorem of {V : Over S} (ψ : ofOver V ⟶ Y) [Etale ψ] [Surjective ψ]
    (h : ∀ {P : AlgebraicSpace S} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
      IsPullback pV pX ψ f → UniversallyClosed pV) :
    existsEtaleOnTarget f := ⟨V, ψ, inferInstance, inferInstance, h⟩

/-- `existsEtaleOnTarget f` supplies a surjective étale scheme atlas of `Y`
along which pullbacks of `f` are universally closed. -/
theorem spec (h : existsEtaleOnTarget f) :
    ∃ (V : Over S) (ψ : ofOver V ⟶ Y),
      Etale ψ ∧ Surjective ψ ∧
        ∀ {P : AlgebraicSpace S} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
          IsPullback pV pX ψ f → UniversallyClosed pV := h

end existsEtaleOnTarget

/-- There is a Zariski covering of `Y` along which every inverse-image
projection of `f` is universally closed. -/
abbrev existsZariskiCover : Prop :=
  Locality.Criteria.existsZariskiCoverOnTarget.{u, u} (@UniversallyClosed S) f

/-- `existsZariskiCover f` is the existence of a Zariski covering of `Y` whose
inverse images under `f` are universally closed over the covering opens. -/
theorem existsZariskiCover_iff : existsZariskiCover f ↔
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i (P : AlgebraicSpace S) (pYi : P ⟶ 𝒰.X i) (pX : P ⟶ X),
        IsPullback pYi pX (𝒰.f i) f → UniversallyClosed pYi := by
  constructor
  · rintro ⟨𝒰, h⟩
    exact ⟨𝒰, fun i P pYi pX sq => h i sq⟩
  · rintro ⟨𝒰, h⟩
    exact ⟨𝒰, fun i {P} {pYi} {pX} sq => h i P pYi pX sq⟩

namespace existsZariskiCover

/-- A Zariski covering of `Y` with universally closed inverse-image projections
of `f` witnesses `existsZariskiCover f`. -/
theorem of (𝒰 : ZariskiCover.{u, u} Y)
    (h : ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
      IsPullback pYi pX (𝒰.f i) f → UniversallyClosed pYi) :
    existsZariskiCover f := ⟨𝒰, h⟩

/-- `existsZariskiCover f` supplies a Zariski covering of `Y` whose inverse
images under `f` are universally closed over the covering opens. -/
theorem spec (h : existsZariskiCover f) :
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
        IsPullback pYi pX (𝒰.f i) f → UniversallyClosed pYi := h

end existsZariskiCover

/-- Closedness of every scheme-valued pullback is equivalent to universal
closedness.  The forward implication descends closedness along the open
quotient map supplied by the canonical étale atlas of an arbitrary scheme
over `S`; the reverse implication is the defining pullback test for
`UniversallyClosed`. -/
theorem forallScheme_iff_universallyClosed :
    Closed.forallScheme f ↔ UniversallyClosed f := by
  constructor
  · intro hf
    rw [universallyClosed_iff_isClosed_of_isPullback f]
    intro Z P g pZ pX sq
    let b : ofOver (AtlasInput.scheme Z) ⟶ Z := AtlasInput.map Z
    let q := pullbackAlongScheme.snd pZ b
    let r := pullbackAlongScheme.fst pZ b
    have sq' : IsPullback q (r ≫ pX) (b ≫ g) f := by
      exact ((pullbackAlongScheme.isPullback pZ b).paste_horiz sq.flip).flip
    have hq : Closed q := hf sq'
    have hqmap : IsClosedMap (Points.map q) := hq.isClosedMap
    have hbopen : IsOpenQuotientMap (Points.map b) := by
      let e := ofOver.pointsHomeomorph (AtlasInput.scheme Z)
      have hmap : IsOpenQuotientMap (Points.mapOfOver b) :=
        Points.isOpenQuotientMap_mapOfOver b (AtlasInput.representableEtale Z)
          (AtlasInput.locallySurjective Z)
      have heq : Points.map b = Points.mapOfOver b ∘ e.symm := by
        funext x
        obtain ⟨y, rfl⟩ := e.surjective x
        change Points.map b (e y) = Points.mapOfOver b (e.symm (e y))
        rw [Points.mapOfOver_apply]
        rw [← ofOver.pointsHomeomorph_toEquiv (AtlasInput.scheme Z)]
        simpa [e]
      rw [heq]
      exact hmap.comp e.symm.isOpenQuotientMap
    apply Closed.of
    intro s hs
    have hpre : IsClosed (Points.map r ⁻¹' s) :=
      hs.preimage (Points.continuous_map r)
    have himg : IsClosed (Points.map q '' (Points.map r ⁻¹' s)) :=
      hqmap _ hpre
    have heqset : Points.map b ⁻¹' (Points.map pZ '' s) =
        Points.map q '' (Points.map r ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨w, hwr, hwq⟩ :=
          Points.exists_of_map_eq (pullbackAlongScheme.isPullback pZ b) z y hzy
        refine ⟨w, ?_, ?_⟩
        · simpa [r, hwr] using hz
        · simpa [q] using hwq
      · rintro ⟨w, hz, hwy⟩
        refine ⟨Points.map r w, hz, ?_⟩
        rw [← hwy]
        exact Points.pullbackComparison_condition
          (pullbackAlongScheme.isPullback pZ b) w
    apply ((Topology.isQuotientMap_iff_isClosed.mp hbopen.isQuotientMap).2 _).mpr
    rw [heqset]
    exact himg
  · intro hf
    exact fun sq => UniversallyClosed.isClosed_of_isPullback sq

/-- For a morphism `f : X ⟶ Y` of algebraic spaces over a scheme
`S`, the following are equivalent: `UniversallyClosed f`; every scheme-valued
base change of `f` has closed projection on points; every affine-scheme-valued
base change of `f` has closed projection on points; some surjective étale
scheme atlas of `Y` has universally closed pullback of `f`; and some Zariski
covering of `Y` has each inverse-image projection `f⁻¹(Yᵢ) ⟶ Yᵢ` universally
closed. -/
theorem tfae :
    List.TFAE [UniversallyClosed f, Closed.forallScheme f, Closed.forallAffine f,
      existsEtaleOnTarget f, existsZariskiCover f] := sorry

/-- A morphism of algebraic spaces is universally closed iff every
scheme-valued base change has closed projection on points. -/
theorem iff_forallScheme : UniversallyClosed f ↔ Closed.forallScheme f :=
  (forallScheme_iff_universallyClosed f).symm

/-- A morphism of algebraic spaces is universally closed iff every
affine-scheme-valued base change has closed projection on points. -/
theorem iff_forallAffine : UniversallyClosed f ↔ Closed.forallAffine f := (tfae f).out 0 2

/-- A morphism of algebraic spaces is universally closed iff some surjective
étale scheme atlas of the target has universally closed pullback. -/
theorem iff_existsEtaleOnTarget :
    UniversallyClosed f ↔ existsEtaleOnTarget f := (tfae f).out 0 3

/-- A morphism of algebraic spaces is universally closed iff some Zariski
covering of the target has universally closed inverse images under `f`. -/
theorem iff_existsZariskiCover :
    UniversallyClosed f ↔ existsZariskiCover f := (tfae f).out 0 4

end UniversallyClosed

end AlgebraicGeometry.AlgebraicSpace
