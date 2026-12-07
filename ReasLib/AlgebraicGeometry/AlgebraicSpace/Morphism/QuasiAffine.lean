module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Operations
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiLocalConditions

/-!
# Quasi-affine morphisms of algebraic spaces

A morphism of algebraic spaces is quasi-affine when every fibre product against an
affine scheme over the target is representable by a quasi-affine scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space over `S` is quasi-affine if it is representable by a
quasi-affine scheme over `S`. -/
@[mk_iff]
class IsQuasiAffine {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a quasi-affine scheme over `S` whose associated algebraic space is
  isomorphic to `X`. -/
  exists_iso :
    ∃ (T : Over S), Nonempty (X ≅ ofOver T) ∧ T.left.IsQuasiAffine

namespace IsQuasiAffine

/-- A quasi-affine algebraic space is isomorphic to the algebraic space associated
to a quasi-affine scheme. -/
theorem spec {S : Scheme.{u}} (X : AlgebraicSpace S) [IsQuasiAffine X] :
    ∃ (T : Over S), Nonempty (X ≅ ofOver T) ∧ T.left.IsQuasiAffine :=
  IsQuasiAffine.exists_iso

/-- An isomorphism with the algebraic space associated to a quasi-affine scheme
witnesses that an algebraic space is quasi-affine. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}
    (e : X ≅ ofOver T) [T.left.IsQuasiAffine] : IsQuasiAffine X :=
  ⟨T, ⟨e⟩, inferInstance⟩

/-- Quasi-affineness of algebraic spaces is invariant under isomorphism. -/
theorem of_iso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (e : X ≅ Y)
    [IsQuasiAffine X] : IsQuasiAffine Y := by
  obtain ⟨T, ⟨eT⟩, hT⟩ := IsQuasiAffine.spec X
  exact ⟨T, ⟨e.symm ≪≫ eT⟩, hT⟩

end IsQuasiAffine

/-- The algebraic space associated to a quasi-affine scheme is quasi-affine. -/
instance instIsQuasiAffine_ofOver {S : Scheme.{u}} (T : Over S)
    [hT : T.left.IsQuasiAffine] : IsQuasiAffine (ofOver T) where
  exists_iso := ⟨T, ⟨Iso.refl (ofOver T)⟩, hT⟩

/-- The algebraic space associated to a scheme `T` over `S` is quasi-affine if and
only if `T` is a quasi-affine scheme. -/
theorem isQuasiAffine_ofOver_iff {S : Scheme.{u}} (T : Over S) :
    IsQuasiAffine (ofOver T) ↔ T.left.IsQuasiAffine := by
  constructor
  · intro h
    obtain ⟨U, ⟨e⟩, hU⟩ := h.exists_iso
    let e' : yoneda.obj T ≅ yoneda.obj U :=
      { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
    let eTU : T ≅ U := Yoneda.fullyFaithful.preimageIso e'
    letI := hU
    let eScheme : T.left ≅ U.left := (Over.forget S).mapIso eTU
    exact Scheme.IsQuasiAffine.of_isAffineHom eScheme.hom
  · intro h
    exact ⟨T, ⟨Iso.refl _⟩, h⟩

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is quasi-affine if for every
affine scheme `Z` and morphism `Z ⟶ Y`, the fibre product `X ×_Y Z` is
representable by a quasi-affine scheme. -/
@[mk_iff]
class QuasiAffine {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square for `f` against an affine scheme is
  a quasi-affine algebraic space. -/
  pullback_isQuasiAffine {Z : Over S} [IsAffine Z.left] {P : AlgebraicSpace S}
      {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} :
      IsPullback pZ pX g f → IsQuasiAffine P

/-- A relatively representable morphism of algebraic spaces is quasi-affine exactly when
its represented pullback along every affine scheme is a quasi-affine scheme. -/
theorem quasiAffineHom_presheaf_iff_isQuasiAffine {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f) :
    (over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf f ↔
      ∀ {Z : Over S} [IsAffine Z.left]
        (g : yoneda.obj Z ⟶ Y.functorOfPoints),
        (hf.pullback g).left.IsQuasiAffine := by
  constructor
  · intro h Z _ g
    exact (quasiAffineHom_iff_of_isAffine (hf.snd g).left).mp
      (h.property g (hf.fst g) (hf.snd g) (hf.isPullback g))
  · intro h
    refine ⟨hf, ?_⟩
    intro a b g fst snd sq
    change QuasiAffineHom snd.left
    intro U
    let aU : Over S := Over.mk (U.1.ι ≫ a.hom)
    let i : aU ⟶ a := Over.homMk U.1.ι
    let bU : Over S := Over.mk ((snd.left ⁻¹ᵁ U.1).ι ≫ b.hom)
    let p : bU ⟶ b := Over.homMk (snd.left ⁻¹ᵁ U.1).ι
    let q : bU ⟶ aU := Over.homMk (snd.left ∣_ U.1) (by
      change (snd.left ∣_ U.1) ≫ (U.1.ι ≫ a.hom) =
        (snd.left ⁻¹ᵁ U.1).ι ≫ b.hom
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, CategoryTheory.Over.w])
    have sqU : IsPullback p q snd i := by
      apply IsPullback.of_map (Over.forget S)
      · apply Over.OverMorphism.ext
        exact (isPullback_morphismRestrict snd.left U.1).flip.w
      · exact (isPullback_morphismRestrict snd.left U.1).flip
    have sq' := (sqU.map yoneda).paste_horiz sq
    let e : bU ≅ hf.pullback (yoneda.map i ≫ g) :=
      Yoneda.fullyFaithful.preimageIso
        (sq'.isoIsPullback _ _ (hf.isPullback (yoneda.map i ≫ g)))
    letI : IsAffine aU.left := U.2
    letI := h (yoneda.map i ≫ g)
    let eScheme : bU.left ≅ (hf.pullback (yoneda.map i ≫ g)).left :=
      (Over.forget S).mapIso e
    exact Scheme.IsQuasiAffine.of_isAffineHom eScheme.hom

namespace QuasiAffine

/-- The identity morphism of an algebraic space is quasi-affine. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : QuasiAffine (𝟙 X) := by
  constructor
  intro Z _ P g pZ pX h
  haveI : IsIso pZ := h.isIso_fst_of_isIso
  exact IsQuasiAffine.of (asIso pZ)

/-- An isomorphism of algebraic spaces is quasi-affine. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    QuasiAffine f := by
  constructor
  intro Z _ P g pZ pX h
  haveI : IsIso pZ := h.isIso_fst_of_isIso
  exact IsQuasiAffine.of (asIso pZ)

/-- A quasi-affine morphism pulls affine schemes back to quasi-affine algebraic
spaces along any `IsPullback` square. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {Z : Over S}
    {P : AlgebraicSpace S} {f : X ⟶ Y} {g : ofOver Z ⟶ Y}
    {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} [QuasiAffine f] [IsAffine Z.left]
    (h : IsPullback pZ pX g f) : IsQuasiAffine P :=
  QuasiAffine.pullback_isQuasiAffine h

/-- A universal affine-scheme pullback condition witnesses that a morphism of
algebraic spaces is quasi-affine. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (h : ∀ {Z : Over S} [IsAffine Z.left] {P : AlgebraicSpace S}
      {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X},
      IsPullback pZ pX g f → IsQuasiAffine P) : QuasiAffine f :=
  ⟨h⟩

end QuasiAffine

/-- The chosen fibre product of a quasi-affine morphism with an affine scheme is a
quasi-affine algebraic space. -/
instance instIsQuasiAffine_pullback {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {Z : Over S} (f : X ⟶ Y) (g : ofOver Z ⟶ Y) [QuasiAffine f]
    [IsAffine Z.left] [HasPullback f g] :
    IsQuasiAffine (pullback f g) :=
  QuasiAffine.spec (IsPullback.of_hasPullback f g).flip

namespace QuasiAffine

/-- The functor of points, used only to transport pullback proofs. -/
private def compositionPointsFunctor (S : Scheme.{u}) :
    AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) where
  obj W := W.functorOfPoints
  map g := g

private instance compositionPointsFunctor_full (S : Scheme.{u}) : (compositionPointsFunctor S).Full where
  map_surjective g := ⟨g, rfl⟩

private instance compositionPointsFunctor_faithful (S : Scheme.{u}) : (compositionPointsFunctor S).Faithful where
  map_injective h := h

/-- A representable morphism with scheme target has scheme source: pull back
along a scheme presentation of the target, whose inverse is an isomorphism. -/
private theorem compositionIsSchemeOfRelativelyRepresentable {S : Scheme.{u}}
    {W V : AlgebraicSpace S} (g : W ⟶ V)
    (hg : yoneda.relativelyRepresentable g) (hV : IsScheme V) : IsScheme W := by
  obtain ⟨T, ⟨e⟩⟩ := hV.exists_scheme
  have sq : IsPullback (C := AlgebraicSpace S)
      (hg.fst e.inv : ofOver (hg.pullback e.inv) ⟶ W)
      (ofOverMap (hg.snd e.inv)) g e.inv := by
    apply IsPullback.of_map (compositionPointsFunctor S) (hg.w e.inv)
    exact hg.isPullback e.inv
  letI := sq.isIso_fst_of_isIso
  exact IsScheme.of
    (@asIso (AlgebraicSpace S) _ (ofOver (hg.pullback e.inv)) W (hg.fst e.inv) _).symm

/-- Quasi-affine morphisms have scheme-valued pullbacks along all schemes.
Affine charts suffice, since being a scheme is Zariski local. -/
private theorem compositionSchemePullbacks {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (hf : QuasiAffine f) :
    Locality.Criteria.forallSchemeObject (@IsScheme S) f := by
  have hlocal := Locality.Criteria.relativeObject_tfae (@IsScheme S)
    (fun W 𝒰 h ↦ @IsScheme.of_zariskiCover S W 𝒰 h)
    (fun g hg h ↦ compositionIsSchemeOfRelativelyRepresentable g hg h) f
  apply (hlocal.out 2 0).mp
  intro Z hZ W g pZ pX sq
  obtain ⟨T, ⟨e⟩, hT⟩ := (QuasiAffine.pullback_isQuasiAffine (self := hf) sq).exists_iso
  exact ⟨T, ⟨e⟩⟩

/-- Compare the affine-object definition with the representable scheme property.
The relative representability is proved from scheme-valued pullbacks, not assumed. -/
private theorem compositionPresheafComparison {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    QuasiAffine f ↔
      (over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf f := by
  constructor
  · intro hf
    have hscheme : Locality.Criteria.forallSchemeObject (@IsScheme S) f :=
      compositionSchemePullbacks f hf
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
      apply IsPullback.of_map (compositionPointsFunctor S) (hrep.w g)
      exact hrep.isPullback g
    have h := QuasiAffine.pullback_isQuasiAffine (self := hf) sq.flip
    exact (isQuasiAffine_ofOver_iff _).mp h
  · intro hf
    refine ⟨?_⟩
    intro Z hZ W g pZ pX sq
    have sq' : IsPullback (C := AlgebraicSpace S) (hf.rep.fst g : ofOver (hf.rep.pullback g) ⟶ X)
        (ofOverMap (hf.rep.snd g)) f g := by
      apply IsPullback.of_map (compositionPointsFunctor S) (hf.rep.w g)
      exact hf.rep.isPullback g
    let e := sq.flip.isoIsPullback X (ofOver Z) sq'
    have hT := (quasiAffineHom_presheaf_iff_isQuasiAffine hf.rep).mp hf g
    exact ⟨hf.rep.pullback g, ⟨{
      hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id,
      inv_hom_id := e.inv_hom_id }⟩, hT⟩

/-- Quasi-affine morphisms of algebraic spaces are stable under composition. -/
instance stableUnderComposition {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderComposition
      (@QuasiAffine S : MorphismProperty (AlgebraicSpace S)) := by
  letI : MorphismProperty.IsStableUnderComposition
      (@QuasiAffineHom : MorphismProperty Scheme.{u}) :=
    ⟨fun _ _ hf hg ↦ QuasiAffineHom.comp hf hg⟩
  letI : (over (@QuasiAffineHom : MorphismProperty Scheme.{u}) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    change (MorphismProperty.inverseImage (@QuasiAffineHom)
      (Over.forget S)).IsStableUnderComposition
    infer_instance
  refine ⟨fun f g hf hg ↦ ?_⟩
  apply (compositionPresheafComparison (f ≫ g)).mpr
  exact ((over (@QuasiAffineHom : MorphismProperty Scheme.{u})).presheaf).comp_mem
    f g ((compositionPresheafComparison f).mp hf)
    ((compositionPresheafComparison g).mp hg)

/-- The composite of two quasi-affine morphisms of algebraic spaces is quasi-affine. -/
instance comp {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) [QuasiAffine f] [QuasiAffine g] :
    QuasiAffine (f ≫ g) :=
  MorphismProperty.comp_mem (@QuasiAffine S) f g inferInstance inferInstance

end QuasiAffine

end AlgebraicGeometry.AlgebraicSpace
