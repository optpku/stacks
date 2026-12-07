module

import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat Base Change for Higher Direct Images

This module records flat base-change comparisons for higher direct images of quasi-coherent
module sheaves along quasi-compact and quasi-separated scheme morphisms.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The specified canonical base-change comparison for higher direct images is invertible.

This is the map constructed by the ringed-space higher-direct-image base-change owner; the
pullback square is transported along the canonical scheme-to-sheafed-space functor. -/
theorem flatBaseChange_pullback_higherDirectImage_isIso
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    IsIso
      (higherDirectImageModuleBaseChangeMap
        (sq.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace)) ℱ i) := sorry

/-- In a cartesian square of schemes with flat base morphism, the specified pullback comparison
of a higher direct image is invertible when the original morphism is quasi-compact and
quasi-separated. -/
theorem flatBaseChange_pullback_higherDirectImage_isomorphic
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    IsIso
      (higherDirectImageModuleBaseChangeMap
        (sq.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace)) ℱ i) := by
  exact flatBaseChange_pullback_higherDirectImage_isIso g' f' f g sq ℱ i

/- The object-level existence statement is retained as a corollary of the specified comparison.
The witness is the canonical map itself, rather than an arbitrary isomorphism. -/
theorem flatBaseChange_pullback_higherDirectImage_objects_isomorphic
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((Scheme.Modules.pullback g).obj
        (higherDirectImageModule f.toShHom ℱ i))
      (higherDirectImageModule f'.toShHom
        ((Scheme.Modules.pullback g').obj ℱ) i) := by
  let c := higherDirectImageModuleBaseChangeMap
    (sq.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace)) ℱ i
  have hc : IsIso c := flatBaseChange_pullback_higherDirectImage_isomorphic g' f' f g sq ℱ i
  exact ⟨(Scheme.Modules.ringedSpaceEquivalence S').inverse.mapIso
    (@asIso _ _ _ _ c hc)⟩

/-- In a cartesian square of schemes, tensoring the pullback of a higher direct image with a
quasi-coherent module flat over the original base identifies it with the higher direct image of
the tensor product of the two pulled-back modules. -/
theorem flatBaseChange_higherDirectImage_isomorphic
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (𝒢 : S'.Modules) [𝒢.IsQuasicoherent]
    (hflat : Scheme.Modules.flatOver 𝒢 g) (i : ℕ) :
    IsIsomorphic
      (𝒢 ⊗ (Scheme.Modules.pullback g).obj
        (higherDirectImageModule f.toShHom ℱ i))
      (higherDirectImageModule f'.toShHom
        (((Scheme.Modules.pullback f').obj 𝒢) ⊗
          ((Scheme.Modules.pullback g').obj ℱ)) i) := sorry

end AlgebraicGeometry.Scheme
