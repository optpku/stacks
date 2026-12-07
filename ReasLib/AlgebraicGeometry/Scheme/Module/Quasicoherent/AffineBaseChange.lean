module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward

/-!
# Affine base change for quasi-coherent modules
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X X' S S' : Scheme.{u}}

/-- The affine base-change specification packages the canonical comparison and the
object-level facade used by existing consumers. -/
theorem affineBaseChange_pushforward_spec
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [IsAffineHom f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso ((AlgebraicGeometry.RingedSpace.Hom.BaseChange.map
      ((sq.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace)) :
          CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)).app ℱ) ∧
      IsIsomorphic
        (((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj ℱ)) : S'.Modules)
        (((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj ℱ)) : S'.Modules) :=
  sorry

/-- The canonical ringed-space-module base-change comparison is invertible for an affine
morphism and a quasi-coherent module. -/
@[stacks 02KG "canonical base-change comparison"]
theorem affineBaseChange_pushforward_isIso
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [IsAffineHom f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso ((AlgebraicGeometry.RingedSpace.Hom.BaseChange.map
      ((sq.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace)) :
          CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)).app ℱ) :=
  (affineBaseChange_pushforward_spec g' f' f g sq ℱ).1

/-- Pushforward of a quasi-coherent module along an affine morphism commutes with arbitrary
cartesian base change. -/
@[stacks 02KG]
theorem affineBaseChange_pushforward_isomorphic
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [IsAffineHom f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic
      (((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj ℱ)) : S'.Modules)
      (((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj ℱ)) : S'.Modules) :=
  (affineBaseChange_pushforward_spec g' f' f g sq ℱ).2

end AlgebraicGeometry.Scheme
