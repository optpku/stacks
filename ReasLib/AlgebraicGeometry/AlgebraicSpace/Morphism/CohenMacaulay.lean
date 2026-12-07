module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.CohenMacaulay.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian

/-!
# Cohen–Macaulay morphisms of algebraic spaces

Pointwise Cohen–Macaulayness is flatness together with Cohen–Macaulay fibre
stalks on an étale scheme square. Global Cohen–Macaulayness is the corresponding
pointwise property and can be characterized by geometric fibre rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MorphismProperty
open Scheme.Germ.MorphismProperty

universe u

/-- The distinguished fibre stalk of an isomorphism of schemes is Cohen–Macaulay:
it is isomorphic to the residue field of the image point. -/
theorem AlgebraicGeometry.Scheme.Hom.cohenMacaulayRing_fiberStalkAt_of_isIso
    {U V : Scheme.{u}} (f : U ⟶ V) [IsIso f] (u : U) :
    CohenMacaulayRing (f.fiberStalkAt u) := by
  let z := f.asFiber u
  let q := f.fiberToSpecResidueField (f u)
  haveI : IsIso q :=
    (IsPullback.of_hasPullback f (V.fromSpecResidueField (f u))).isIso_snd_of_isIso
  have hq : q z = IsLocalRing.closedPoint (V.residueField (f u)) :=
    Scheme.Hom.fiberToSpecResidueField_apply _ _ _
  let e : f.fiberStalkAt u ≅ V.residueField (f u) :=
    (asIso (q.stalkMap z)).symm ≪≫
      (Spec (V.residueField (f u))).presheaf.stalkCongr (.of_eq hq) ≪≫
        stalkClosedPointIso (V.residueField (f u))
  exact ObjectProperty.prop_of_iso
    (fun A : CommRingCat ↦ CohenMacaulayRing A) e.symm
    ⟨inferInstance, inferInstance⟩

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces is Cohen–Macaulay at a point `x`
of `X` if it is flat at `x` and some étale scheme square through `x` has
Cohen–Macaulay fibre stalk. -/
def CohenMacaulayAt {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Points X) : Prop :=
  FlatAt f x ∧ existsEtaleSquareAt fiberStalkCohenMacaulay f x

/-- Cohen–Macaulayness at a point unpacks as flatness at that point together
with an étale scheme square whose induced germ morphism has Cohen–Macaulay
fibre stalk. -/
theorem cohenMacaulayAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (x : Points X) :
    CohenMacaulayAt f x ↔
      FlatAt f x ∧ existsEtaleSquareAt fiberStalkCohenMacaulay f x :=
  Iff.rfl

/-- Pointwise Cohen–Macaulayness is equivalent to flatness at the point together
with the fibre-stalk Cohen–Macaulay property on every étale scheme square
through that point. -/
theorem cohenMacaulayAt_iff_forallEtaleSquareAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (x : Points X) :
    CohenMacaulayAt f x ↔
      FlatAt f x ∧ forallEtaleSquareAt fiberStalkCohenMacaulay f x :=
  and_congr_right fun _ ↦
    (forallEtaleSquareAt_iff_existsEtaleSquareAt
      fiberStalkCohenMacaulay_isEtaleLocal f x).symm

/-- The germ morphism induced by a morphism of schemes over `S` has Cohen–Macaulay
fibre stalk if and only if the fibre stalk of the underlying scheme morphism at
the distinguished source point is a Cohen–Macaulay ring. -/
theorem fiberStalkCohenMacaulay_ofOverGermHom_iff {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (u : U.left) :
    fiberStalkCohenMacaulay (ofOverGermHom h u) ↔
      CohenMacaulayRing (h.left.fiberStalkAt u) := by
  rw [ofOverGermHom, Scheme.Germ.Hom.ofGlobal_mk,
    fiberStalkCohenMacaulay_mk_iff]
  let i := (⊤ : U.left.Opens).ι
  let u' : (⊤ : U.left.Opens).toScheme := ⟨u, trivial⟩
  haveI : IsIso i := inferInstanceAs (IsIso U.left.topIso.hom)
  let p : (i ≫ h.left).fiber (h.left u) ⟶ h.left.fiber (h.left u) :=
    Limits.pullback.map (i ≫ h.left) (V.left.fromSpecResidueField (h.left u))
      h.left (V.left.fromSpecResidueField (h.left u)) i (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  haveI : IsIso p := by
    dsimp only [p]
    exact Limits.pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hp : p ((i ≫ h.left).asFiber u') = h.left.asFiber u := by
    apply (h.left.fiberι (h.left u)).isEmbedding.injective
    change (p ≫ h.left.fiberι (h.left u)) ((i ≫ h.left).asFiber u') = _
    rw [show p ≫ h.left.fiberι (h.left u) =
      (i ≫ h.left).fiberι (h.left u) ≫ i from Limits.pullback.lift_fst _ _ _]
    rw [Scheme.Hom.comp_apply]
    change i ((i ≫ h.left).fiberι ((i ≫ h.left) u') ((i ≫ h.left).asFiber u')) =
      h.left.fiberι (h.left u) (h.left.asFiber u)
    rw [Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]
    rfl
  exact (ObjectProperty.prop_iff_of_isIso
    (fun A : CommRingCat ↦ CohenMacaulayRing A)
    (p.stalkMap ((i ≫ h.left).asFiber u'))).symm.trans
      (ObjectProperty.prop_iff_of_iso
        (fun A : CommRingCat ↦ CohenMacaulayRing A)
        ((h.left.fiber (h.left u)).presheaf.stalkCongr (.of_eq hp)))

namespace CohenMacaulayAt

/-- A morphism that is Cohen–Macaulay at a point is flat there. -/
theorem flatAt {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    {x : Points X} (h : CohenMacaulayAt f x) : FlatAt f x :=
  h.1

/-- Flatness at `x` together with an étale scheme square through `x` whose
induced germ morphism has Cohen–Macaulay fibre stalk witnesses
`CohenMacaulayAt f x`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {x : Points X}
    (hflat : FlatAt f x)
    (hQ : existsEtaleSquareAt fiberStalkCohenMacaulay f x) :
    CohenMacaulayAt f x :=
  ⟨hflat, hQ⟩

end CohenMacaulayAt

/-- A morphism `f : X ⟶ Y` of algebraic spaces is Cohen–Macaulay if it is
Cohen–Macaulay at every point of `X`. -/
class CohenMacaulay {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop where
  /-- The morphism is Cohen–Macaulay at every point of the source. -/
  pointwise : ∀ x : Points X, CohenMacaulayAt f x

/-- A morphism of algebraic spaces is Cohen–Macaulay if and only if it is
Cohen–Macaulay at every point of its source. -/
theorem cohenMacaulay_iff_forall_cohenMacaulayAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    CohenMacaulay f ↔ ∀ x : Points X, CohenMacaulayAt f x :=
  ⟨fun h ↦ @CohenMacaulay.pointwise _ _ _ _ h, fun h ↦ ⟨h⟩⟩

namespace CohenMacaulay

/-- A Cohen–Macaulay morphism of algebraic spaces is Cohen–Macaulay at every
point of its source, and in particular flat. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [CohenMacaulay f] :
    (∀ x : Points X, CohenMacaulayAt f x) ∧ Flat f :=
  ⟨CohenMacaulay.pointwise,
    (flat_iff_forall_flatAt f).2 fun x ↦ (CohenMacaulay.pointwise x).1⟩

/-- Every Cohen–Macaulay morphism of algebraic spaces is flat. -/
instance instFlat {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [CohenMacaulay f] : Flat f :=
  (CohenMacaulay.spec f).2

set_option backward.isDefEq.respectTransparency false in
/-- The identity morphism of an algebraic space is Cohen–Macaulay. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : CohenMacaulay (𝟙 X) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, a, ha, hs⟩ := X.atlas
  obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver a ha hs).surjective x
  have hw : (a : ofOver U ⟶ X) ≫ 𝟙 X = ofOverMap (𝟙 U) ≫ a := by
    change a ≫ (𝟙 X.functorOfPoints) = yoneda.map (𝟙 U) ≫ a
    calc
      a ≫ 𝟙 X.functorOfPoints = a := Category.comp_id a
      _ = 𝟙 (yoneda.obj U) ≫ a := (Category.id_comp a).symm
      _ = yoneda.map (𝟙 U) ≫ a :=
        congrArg (fun t : yoneda.obj U ⟶ yoneda.obj U ↦ t ≫ a) (yoneda.map_id U).symm
  constructor
  · refine ⟨U, U, a, a, 𝟙 U, u, ha, ha, hw, hu, ?_⟩
    exact AlgebraicGeometry.Flat.stalkMap (𝟙 U.left) u
  · refine existsEtaleSquareAt.of a a (𝟙 U) u ha ha hw hu ?_
    rw [ofOverGermHom, Scheme.Germ.Hom.ofGlobal_mk]
    refine ⟨_, rfl, ?_⟩
    haveI : IsIso (⊤ : U.left.Opens).ι :=
      inferInstanceAs (IsIso U.left.topIso.hom)
    exact Scheme.Hom.cohenMacaulayRing_fiberStalkAt_of_isIso
      ((⊤ : U.left.Opens).ι ≫ 𝟙 U.left) ⟨u, trivial⟩

/-- A Cohen–Macaulay morphism of schemes over `S` is Cohen–Macaulay as a
morphism of algebraic spaces. -/
instance ofOverMap {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V)
    [AlgebraicGeometry.CohenMacaulay h.left] : CohenMacaulay (ofOverMap h) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (ofOver.pointsEquiv U).surjective x
  have hcm := AlgebraicGeometry.CohenMacaulay.pointwise (f := h.left) u
  constructor
  · exact ⟨U, V, 𝟙 _, 𝟙 _, h, u,
      ofOver_id_presheaf_etale U, ofOver_id_presheaf_etale V,
      by simp, by simp, hcm.1⟩
  · exact existsEtaleSquareAt.of (𝟙 _) (𝟙 _) h u
      (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V)
      (by simp) (by simp [Points.mapOfOver])
      ((fiberStalkCohenMacaulay_ofOverGermHom_iff h u).2 hcm.2)

end CohenMacaulay

/-- The fibres of the base change `X_V ⟶ V` along a morphism from a scheme are
Cohen–Macaulay algebraic spaces. -/
def fibersCohenMacaulay {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (b : ofOver V ⟶ Y) : Prop :=
  ∀ v : V.left,
    hasEtaleLocal (Scheme.CohenMacaulay : ObjectProperty Scheme.{u})
      (residueFiberOver (pullbackAlongScheme.snd f b) (𝟙 (ofOver V)) v)

/-- `fibersCohenMacaulay f b` unpacks as Cohen–Macaulayness of every
residue-field fibre of `pullbackAlongScheme.snd f b`. -/
theorem fibersCohenMacaulay_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {V : Over S} (b : ofOver V ⟶ Y) :
    fibersCohenMacaulay f b ↔
      ∀ v : V.left,
        hasEtaleLocal (Scheme.CohenMacaulay : ObjectProperty Scheme.{u})
          (residueFiberOver (pullbackAlongScheme.snd f b) (𝟙 (ofOver V)) v) :=
  Iff.rfl

namespace fibersCohenMacaulay

/-- If the fibres of `X_V ⟶ V` are Cohen–Macaulay, then the residue-field fibre
at `v` is a Cohen–Macaulay algebraic space. -/
theorem apply {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {V : Over S}
    {b : ofOver V ⟶ Y} (h : fibersCohenMacaulay f b) (v : V.left) :
    hasEtaleLocal (Scheme.CohenMacaulay : ObjectProperty Scheme.{u})
      (residueFiberOver (pullbackAlongScheme.snd f b) (𝟙 (ofOver V)) v) :=
  h v

end fibersCohenMacaulay

/-- Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume the fibres of `f` are locally Noetherian.
The following are equivalent: `f` is Cohen–Macaulay; `f` is flat and for some
surjective étale morphism `V ⟶ Y` with `V` a scheme, the fibres of `X_V ⟶ V`
are Cohen–Macaulay algebraic spaces; and `f` is flat and for any étale
morphism `V ⟶ Y` with `V` a scheme, the fibres of `X_V ⟶ V` are Cohen–Macaulay
algebraic spaces. -/
@[stacks 0E0W]
theorem cohenMacaulay_tfae {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyNoetherianFibers f] :
    List.TFAE
      [ CohenMacaulay f
      , Flat f ∧
          ∃ (V : Over S) (b : ofOver V ⟶ Y),
            (over (@AlgebraicGeometry.Etale)).presheaf b ∧
              Surjective b ∧ fibersCohenMacaulay f b
      , Flat f ∧
          ∀ (V : Over S) (b : ofOver V ⟶ Y),
            (over (@AlgebraicGeometry.Etale)).presheaf b →
              fibersCohenMacaulay f b ] :=
  sorry

/-- Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume the fibres of `f` are locally Noetherian.
Given `x` in `|X|` with image `y = Points.map f x` in `|Y|`, `f` is
Cohen–Macaulay at `x` if and only if
`etaleLocalRingMap f xbar : 𝒪_{Y, ȳ} ⟶ 𝒪_{X, x̄}` is flat and
`fiberEtaleLocalRing f xbar` is a Cohen–Macaulay ring, for a geometric point
`xbar` lying over `x`. -/
@[stacks 0E0W]
theorem cohenMacaulayAt_iff_etaleLocalRing {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyNoetherianFibers f]
    (xbar : GeometricPoint X) (x : Points X) (hx : xbar.liesOver x) :
    CohenMacaulayAt f x ↔
      (etaleLocalRingMap f xbar).Flat ∧
        CohenMacaulayRing (fiberEtaleLocalRing f xbar) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
