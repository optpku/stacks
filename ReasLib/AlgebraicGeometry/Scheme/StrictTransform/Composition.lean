module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Blowup
import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.EffectiveCartier

/-!
# Composition of strict transforms

This file compares strict transforms along two successive blowups with the strict transform
along their composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-! The canonical quotient map from the common direct pullback to the
pushforward of the iterated strict transform.  It is obtained by transporting
the two successive quotient maps across pullback composition and the
pullback-pasting isomorphism, then taking the canonical pullback--pushforward
adjoint transpose. -/
noncomputable def strictTransformModule_iteratedQuotientMap
    {S S' S'' X : Scheme.{u}}
    (Z : S.IdealSheafData) (b : S' ⟶ S)
    (Z' : S'.IdealSheafData) (b' : S'' ⟶ S')
    (f : X ⟶ S) (ℱ : X.Modules) :
    (strictTransformPullbackFunctor (b' ≫ b) f).obj ℱ ⟶
      ((Scheme.Modules.pushforward (pullbackLeftPullbackSndIso f b b').hom).obj
        (strictTransformModule b' (Z'.comap b') (pullback.snd f b)
          (strictTransformModule b (Z.comap b) f ℱ))) := by
  let c := pullbackLeftPullbackSndIso f b b'
  let p := pullback.fst f b
  let q := pullback.fst (pullback.snd f b) b'
  let p₀ := pullback.fst f (b' ≫ b)
  let h := pullbackLeftPullbackSndIso_hom_fst f b b'
  let β :
      (Scheme.Modules.pullback c.hom).obj
          ((Scheme.Modules.pullback p₀).obj ℱ) ⟶
        strictTransformModule b' (Z'.comap b') (pullback.snd f b)
          (strictTransformModule b (Z.comap b) f ℱ) :=
    (Scheme.Modules.pullbackComp c.hom p₀).hom.app ℱ ≫
      (Scheme.Modules.pullbackCongr h).hom.app ℱ ≫
      (Scheme.Modules.pullbackComp q p).inv.app ℱ ≫
      (Scheme.Modules.pullback q).map
        (strictTransformπ b (Z.comap b) f ℱ) ≫
      strictTransformπ b' (Z'.comap b') (pullback.snd f b)
        (strictTransformModule b (Z.comap b) f ℱ)
  exact (Scheme.Modules.pullbackPushforwardAdjunction c.hom).homEquiv _ _ β

/-- If two successive blowups compose to the blowup in a center whose support is the union of
the first center and the image of the second, then the direct strict transform of a
quasicoherent module is isomorphic to its iterated strict transform after the canonical
pullback-pasting transport. -/
theorem strictTransformModule_isomorphic_pushforward_iteratedStrictTransform
    {S S' S'' X : Scheme.{u}} (Z : S.IdealSheafData)
    (b : S' ⟶ S) [IsBlowup b Z]
    (Z' : S'.IdealSheafData) (b' : S'' ⟶ S') [IsBlowup b' Z']
    (Y : S.IdealSheafData)
    (hY : (Y.support : Set S) = (Z.support : Set S) ∪ b.base '' (Z'.support : Set S'))
    [IsBlowup (b' ≫ b) Y]
    (f : X ⟶ S) (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    ∃ e :
        strictTransformModule (b' ≫ b) (Y.comap (b' ≫ b)) f ℱ ≅
          ((Scheme.Modules.pushforward (pullbackLeftPullbackSndIso f b b').hom).obj
            (strictTransformModule b' (Z'.comap b') (pullback.snd f b)
              (strictTransformModule b (Z.comap b) f ℱ))),
      strictTransformπ (b' ≫ b) (Y.comap (b' ≫ b)) f ℱ ≫ e.hom =
        strictTransformModule_iteratedQuotientMap Z b Z' b' f ℱ := sorry

end Scheme.Modules

/-- If two successive blowups compose to the blowup in a center whose support is the union of
the first center and the image of the second, then the direct strict transform of a scheme is
isomorphic to its iterated strict transform. -/
theorem strictTransform_isomorphic_iteratedStrictTransform
    {S S' S'' X : Scheme.{u}} (Z : S.IdealSheafData)
    (b : S' ⟶ S) [IsBlowup b Z]
    (Z' : S'.IdealSheafData) (b' : S'' ⟶ S') [IsBlowup b' Z']
    (Y : S.IdealSheafData)
    (hY : (Y.support : Set S) = (Z.support : Set S) ∪ b.base '' (Z'.support : Set S'))
    [IsBlowup (b' ≫ b) Y]
    (f : X ⟶ S) :
    ∃ e :
        strictTransform (b' ≫ b) (Y.comap (b' ≫ b)) f ≅
          strictTransform b' (Z'.comap b') (strictTransformSnd b (Z.comap b) f),
      e.hom ≫
          (strictTransformIdealSheafData b' (Z'.comap b')
            (strictTransformSnd b (Z.comap b) f)).subschemeι ≫
          pullback.map
            (strictTransformSnd b (Z.comap b) f) b'
            (pullback.snd f b) b'
            (strictTransformIdealSheafData b (Z.comap b) f).subschemeι (𝟙 S'') (𝟙 S')
            (by rfl) (by simp) ≫
          (pullbackLeftPullbackSndIso f b b').hom =
        (strictTransformIdealSheafData (b' ≫ b) (Y.comap (b' ≫ b)) f).subschemeι := sorry

end AlgebraicGeometry
