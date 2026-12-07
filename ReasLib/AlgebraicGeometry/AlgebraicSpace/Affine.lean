module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Affine algebraic spaces and morphisms

This module records affineness for algebraic spaces and their morphisms over a
scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space over `S` is affine if it is representable by an affine
scheme over `S`. -/
@[mk_iff]
class IsAffine {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is an affine scheme over `S` whose associated algebraic space is
  isomorphic to `X`. -/
  exists_affineScheme :
    ∃ (T : Over S), AlgebraicGeometry.IsAffine T.left ∧ Nonempty (X ≅ ofOver T)

namespace IsAffine

/-- An affine algebraic space is isomorphic to the algebraic space associated
to an affine scheme. -/
theorem spec {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    ∃ (T : Over S), AlgebraicGeometry.IsAffine T.left ∧ Nonempty (X ≅ ofOver T) :=
  IsAffine.exists_affineScheme

/-- An isomorphism with the algebraic space associated to an affine scheme
witnesses that an algebraic space is affine. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}
    [AlgebraicGeometry.IsAffine T.left] (e : X ≅ ofOver T) : IsAffine X :=
  ⟨⟨T, inferInstance, ⟨e⟩⟩⟩

/-- Affineness supplies a representation of the entire functor of points,
not merely an object with a morphism to the space. The certificate is obtained
from the defining affine-scheme witness, without an admitted existence lemma. -/
instance functorOfPoints_isRepresentable {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAffine X] : X.functorOfPoints.IsRepresentable := by
  obtain ⟨T, _, ⟨e⟩⟩ := IsAffine.spec X
  exact Functor.IsRepresentable.mk' (X := T)
    { hom := e.inv
      inv := e.hom
      hom_inv_id := e.inv_hom_id
      inv_hom_id := e.hom_inv_id }

/-- Every Yoneda representative of an affine space is affine. In particular
this applies to the mathlib representative used for an actual pullback functor. -/
theorem isAffine_of_representation {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsAffine X] {T : Over S} (e : yoneda.obj T ≅ X.functorOfPoints) :
    AlgebraicGeometry.IsAffine T.left := by
  obtain ⟨U, hU, ⟨eU⟩⟩ := IsAffine.spec X
  let e' : T ≅ U := Yoneda.fullyFaithful.preimageIso
    (e ≪≫
      { hom := eU.hom
        inv := eU.inv
        hom_inv_id := eU.hom_inv_id
        inv_hom_id := eU.inv_hom_id })
  let e'' : T.left ≅ U.left := (Over.forget S).mapIso e'
  exact @isAffine_of_isAffineHom _ _ e''.hom (by infer_instance) hU

end IsAffine

/-- The algebraic space associated to an affine scheme is affine. -/
instance instIsAffine_ofOver {S : Scheme.{u}} (T : Over S)
    [hT : AlgebraicGeometry.IsAffine T.left] : IsAffine (ofOver T) where
  exists_affineScheme := ⟨T, hT, ⟨Iso.refl (ofOver T)⟩⟩

/-- The algebraic space associated to a scheme `T` over `S` is affine if and only
if `T` is an affine scheme. -/
theorem isAffine_ofOver_iff {S : Scheme.{u}} (T : Over S) :
    IsAffine (ofOver T) ↔ AlgebraicGeometry.IsAffine T.left := by
  constructor
  · intro h
    letI := h
    exact IsAffine.isAffine_of_representation (X := ofOver T) (Iso.refl _)
  · intro h
    letI := h
    infer_instance

/-- An algebraic space is affine if and only if its functor of points is
representable by an affine scheme. -/
theorem isAffine_iff_functorOfPoints {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAffine X ↔
      ∃ (T : Over S), AlgebraicGeometry.IsAffine T.left ∧
        Nonempty (X.functorOfPoints ≅ yoneda.obj T) := by
  constructor
  · intro h
    obtain ⟨T, hT, ⟨e⟩⟩ := h.exists_affineScheme
    exact ⟨T, hT, ⟨
      { hom := e.hom
        inv := e.inv
        hom_inv_id := e.hom_inv_id
        inv_hom_id := e.inv_hom_id }⟩⟩
  · rintro ⟨T, hT, ⟨e⟩⟩
    exact ⟨⟨T, hT, ⟨
      { hom := e.hom
        inv := e.inv
        hom_inv_id := e.hom_inv_id
        inv_hom_id := e.inv_hom_id }⟩⟩⟩

/-- A morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S` is affine if for every
affine scheme `Z` and morphism `Z ⟶ Y`, the fibre product `X ×_Y Z` is
representable by an affine scheme. -/
@[mk_iff]
class Affine {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square for `f` against an affine scheme is
  an affine algebraic space. -/
  pullback_isAffine {Z : Over S} [AlgebraicGeometry.IsAffine Z.left]
      {P : AlgebraicSpace S} {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} :
      IsPullback pZ pX g f → IsAffine P

namespace Affine

/-- The identity morphism of an algebraic space is affine. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Affine (𝟙 X) := by
  constructor
  intro Z _ P g pZ pX h
  exact IsAffine.of (h.isoIsPullback _ _ (IsPullback.of_id_fst))

/-- An isomorphism of algebraic spaces is affine. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    Affine f := by
  constructor
  intro Z _ P g pZ pX h
  letI := h.isIso_fst_of_isIso
  exact IsAffine.of (asIso pZ)

/-- Affine morphisms of algebraic spaces are stable under composition. -/
instance isStableUnderComposition {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderComposition
      (@Affine S : MorphismProperty (AlgebraicSpace S)) := by
  constructor
  intro X Y Z f g hf hg
  constructor
  intro T _ P k pT pX h
  have hQ := IsPullback.of_hasPullback k g
  have hA : IsAffine (Limits.pullback k g) := hg.pullback_isAffine hQ
  obtain ⟨U, hU, ⟨e⟩⟩ := hA.exists_affineScheme
  letI := hU
  have hQ' : IsPullback (e.inv ≫ Limits.pullback.fst k g)
      (e.inv ≫ Limits.pullback.snd k g) k g :=
    hQ.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact hf.pullback_isAffine (h.of_right' hQ')

/-- The composite of two affine morphisms of algebraic spaces is affine. -/
instance comp {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Affine f] [Affine g] :
    Affine (f ≫ g) :=
  MorphismProperty.comp_mem (@Affine S) f g inferInstance inferInstance

/-- An affine morphism pulls affine schemes back to affine algebraic spaces
along any `IsPullback` square. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {Z : Over S}
    {P : AlgebraicSpace S} {f : X ⟶ Y} {g : ofOver Z ⟶ Y}
    {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} [Affine f] [AlgebraicGeometry.IsAffine Z.left]
    (h : IsPullback pZ pX g f) : IsAffine P :=
  Affine.pullback_isAffine h

/-- A universal affine-scheme pullback condition witnesses that a morphism of
algebraic spaces is affine. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (h : ∀ {Z : Over S} [AlgebraicGeometry.IsAffine Z.left] {P : AlgebraicSpace S}
      {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X},
      IsPullback pZ pX g f → IsAffine P) : Affine f :=
  ⟨h⟩

end Affine

/-- The chosen fibre product of an affine morphism with an affine scheme is an
affine algebraic space. -/
instance instIsAffine_pullback {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {Z : Over S} (f : X ⟶ Y) (g : ofOver Z ⟶ Y) [Affine f]
    [AlgebraicGeometry.IsAffine Z.left] [HasPullback f g] :
    IsAffine (pullback f g) :=
  Affine.spec (IsPullback.of_hasPullback f g).flip

end AlgebraicGeometry.AlgebraicSpace
