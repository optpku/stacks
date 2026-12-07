module

public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange

/-!
# Pushforward of strict transforms

This file records compatibility between strict transforms and pushforward along affine morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The morphism between strict-transform ambient schemes induced by base change of a morphism
over the same scheme. -/
abbrev strictTransformBaseChangeMap
    {S S' X Y : Scheme.{u}} (b : S' ⟶ S) (g : X ⟶ Y) (y : Y ⟶ S) :
    strictTransformAmbient b (g ≫ y) ⟶ strictTransformAmbient b y :=
  ((Over.pullback b).map
    (Over.homMk g : Over.mk (g ≫ y) ⟶ Over.mk y)).left

/-- The cartesian square defining the base-change morphism of strict-transform ambients. -/
theorem strictTransformBaseChangeCommSq
    {S S' X Y : Scheme.{u}} (b : S' ⟶ S) (g : X ⟶ Y) (y : Y ⟶ S) :
    CommSq (pullback.fst (g ≫ y) b) (strictTransformBaseChangeMap b g y)
      g (pullback.fst y b) := by
  refine ⟨?_⟩
  change pullback.fst (g ≫ y) b ≫ g =
    pullback.lift (pullback.fst (g ≫ y) b ≫ g)
      (pullback.snd (g ≫ y) b) _ ≫ pullback.fst y b
  rw [pullback.lift_fst]

namespace Scheme.Modules

/-- The canonical base-change map on module sheaves, evaluated at `ℱ`, for the square of
strict-transform ambients. -/
noncomputable def strictTransformPushforwardBaseChangeMap
    {S S' X Y : Scheme.{u}} (I : S.IdealSheafData) (b : S' ⟶ S) (g : X ⟶ Y) (y : Y ⟶ S)
    (ℱ : X.Modules) :
    ((strictTransformPullbackFunctor b y).obj ((Scheme.Modules.pushforward g).obj ℱ)) ⟶
      ((Scheme.Modules.pushforward (strictTransformBaseChangeMap b g y)).obj
        (strictTransformModule b (I.comap b) (g ≫ y) ℱ)) :=
  (RingedSpace.Hom.BaseChange.map
    ((strictTransformBaseChangeCommSq b g y).map
      (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace))).app ℱ ≫
    (Scheme.Modules.pushforward (strictTransformBaseChangeMap b g y)).map
      (strictTransformπ b (I.comap b) (g ≫ y) ℱ)

/-- For a blowup, pushforward along the base change of an affine morphism carries the strict
transform of a quasicoherent module to an object isomorphic to the strict transform of its
pushforward, compatibly with the canonical quotient maps. -/
theorem pushforward_strictTransformModule_isomorphic_of_isAffineHom_canonical
    {S S' X Y : Scheme.{u}} (I : S.IdealSheafData) (b : S' ⟶ S) [IsBlowup b I]
    (g : X ⟶ Y) (y : Y ⟶ S) [IsAffineHom g]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    ∃ e :
      (((Scheme.Modules.pushforward (strictTransformBaseChangeMap b g y)).obj
        (strictTransformModule b (I.comap b) (g ≫ y) ℱ) :
          (strictTransformAmbient b y).Modules)) ≅
        strictTransformModule b (I.comap b) y ((Scheme.Modules.pushforward g).obj ℱ),
      strictTransformPushforwardBaseChangeMap I b g y ℱ ≫ e.hom =
        strictTransformπ b (I.comap b) y ((Scheme.Modules.pushforward g).obj ℱ) := sorry

/-- For a blowup, pushforward along the base change of an affine morphism carries the strict
transform of a quasicoherent module to an object isomorphic to the strict transform of its
pushforward. -/
theorem pushforward_strictTransformModule_isomorphic_of_isAffineHom
    {S S' X Y : Scheme.{u}} (I : S.IdealSheafData) (b : S' ⟶ S) [IsBlowup b I]
    (g : X ⟶ Y) (y : Y ⟶ S) [IsAffineHom g]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic
      (((Scheme.Modules.pushforward (strictTransformBaseChangeMap b g y)).obj
        (strictTransformModule b (I.comap b) (g ≫ y) ℱ) :
          (strictTransformAmbient b y).Modules))
      (strictTransformModule b (I.comap b) y ((Scheme.Modules.pushforward g).obj ℱ)) := by
  rcases pushforward_strictTransformModule_isomorphic_of_isAffineHom_canonical
      I b g y ℱ with ⟨e, _⟩
  exact ⟨e⟩

end Scheme.Modules

end AlgebraicGeometry
