module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback
import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Stability
import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Faithful
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Fpqc

/-!
# Full faithfulness of pullback for scheme descent data

Pullback on singleton-family scheme descent data is fully faithful along an fpqc covering
morphism, and also along any morphism whose domain covers the common base fpqc-locally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

/-- The family morphism associated to a square over the identity of the base. -/
def singletonHom {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X' ⟶ X) (sq : CommSq f a' a (𝟙 S)) :
    SemiRepresentableFamily.Over.Hom
      (SemiRepresentableFamily.Over.map (Over.map (𝟙 S))
        (SemiRepresentableFamily.Over.ofArrows (fun _ : PUnit.{1} ↦ X') (fun _ ↦ a')))
      (SemiRepresentableFamily.Over.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ a)) where
  α _ := PUnit.unit
  f _ := Over.homMk f sq.w

/-- For an fpqc top arrow the local cover is that arrow itself. -/
def singletonLocalCover {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X' ⟶ X) (sq : CommSq f a' a (𝟙 S)) :
    LocalCover (singletonHom a a' f sq) where
  cover _ := SemiRepresentableFamily.Over.ofArrows (fun _ : Unit ↦ X') (fun _ ↦ f)
  index _ _ := PUnit.unit
  lift _ _ := 𝟙 X'
  w _ _ := by simpa using sq.w.symm

/-- The actual morphism descended along a singleton fpqc top arrow. -/
def singletonPreimage {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X' ⟶ X) (sq : CommSq f a' a (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk f))
    {D E : DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ a)}
    (ψ : (functor a a' (𝟙 S) f sq).obj D ⟶ (functor a a' (𝟙 S) f sq).obj E) :
    D ⟶ E :=
  preimageOfLocalCover (singletonHom a a' f sq) (singletonLocalCover a a' f sq)
    (fun _ ↦ hfpqc) ψ

/-- The singleton preimage recovers the given morphism on the fpqc top arrow. -/
theorem singletonPreimage_fac {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X' ⟶ X) (sq : CommSq f a' a (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk f))
    {D E : DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ a)}
    (ψ : (functor a a' (𝟙 S) f sq).obj D ⟶ (functor a a' (𝟙 S) f sq).obj E) :
    (Over.pullback f).map ((singletonPreimage a a' f sq hfpqc ψ).hom PUnit.unit) =
      ψ.hom PUnit.unit := by
  exact congrArg (fun η ↦ η.hom PUnit.unit)
    (map_preimageOfLocalCover (singletonHom a a' f sq)
      (singletonLocalCover a a' f sq) (fun _ ↦ hfpqc) ψ)

/-- Pullback on singleton-family descent data along an fpqc covering over a common base is
fully faithful. -/
theorem fullyFaithful {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X' ⟶ X) (sq : CommSq f a' a (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk f)) :
    Nonempty (functor a a' (𝟙 S) f sq).FullyFaithful :=
  ⟨fullyFaithfulOfLocalCover (singletonHom a a' f sq)
    (singletonLocalCover a a' f sq) (fun _ ↦ hfpqc)⟩

/-- For an fpqc domain, cover the target by its base change along the domain. -/
def domainLocalCover {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X ⟶ X') (sq : CommSq f a a' (𝟙 S)) :
    LocalCover (singletonHom a' a f sq) where
  cover _ := SemiRepresentableFamily.Over.ofArrows
    (fun _ : Unit ↦ pullback a' a) (fun _ ↦ pullback.fst a' a)
  index _ _ := PUnit.unit
  lift _ _ := pullback.snd a' a
  w _ _ := (pullback.condition (f := a') (g := a)).symm

/-- An actual preimage when the domain covers the base fpqc-locally. -/
def domainPreimage {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X ⟶ X') (sq : CommSq f a a' (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk a))
    {D E : DescentData (fun _ : PUnit.{1} ↦ X') (fun _ ↦ a')}
    (ψ : (functor a' a (𝟙 S) f sq).obj D ⟶ (functor a' a (𝟙 S) f sq).obj E) :
    D ⟶ E :=
  preimageOfLocalCover (singletonHom a' a f sq) (domainLocalCover a a' f sq)
    (fun _ ↦ fpqcCovering_pullback (fun _ : Unit ↦ Over.mk a) hfpqc a') ψ

/-- The domain preimage recovers the supplied local morphism. -/
theorem domainPreimage_fac {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X ⟶ X') (sq : CommSq f a a' (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk a))
    {D E : DescentData (fun _ : PUnit.{1} ↦ X') (fun _ ↦ a')}
    (ψ : (functor a' a (𝟙 S) f sq).obj D ⟶ (functor a' a (𝟙 S) f sq).obj E) :
    (Over.pullback f).map ((domainPreimage a a' f sq hfpqc ψ).hom PUnit.unit) =
      ψ.hom PUnit.unit := by
  exact congrArg (fun η ↦ η.hom PUnit.unit)
    (map_preimageOfLocalCover (singletonHom a' a f sq) (domainLocalCover a a' f sq)
      (fun _ ↦ fpqcCovering_pullback (fun _ : Unit ↦ Over.mk a) hfpqc a') ψ)

/-- Pullback on singleton-family descent data along a morphism over a common base is fully
faithful when the domain structure morphism is an fpqc covering. -/
theorem fullyFaithfulOfFpqcDomain {X X' S : Scheme.{u}} (a : X ⟶ S) (a' : X' ⟶ S)
    (f : X ⟶ X') (sq : CommSq f a a' (𝟙 S))
    (hfpqc : Scheme.FpqcCovering (fun _ : Unit ↦ Over.mk a)) :
    Nonempty (functor a' a (𝟙 S) f sq).FullyFaithful :=
  ⟨fullyFaithfulOfLocalCover (singletonHom a' a f sq) (domainLocalCover a a' f sq)
    (fun _ ↦ fpqcCovering_pullback (fun _ : Unit ↦ Over.mk a) hfpqc a')⟩

end AlgebraicGeometry.Scheme.DescentData.Pullback
