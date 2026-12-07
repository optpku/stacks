module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for modules on ringed spaces

The module base-change transformation for a commutative square of ringed spaces is the mate of
the canonical pullback-composition isomorphism.  This file owns both the pullback square and its
right mate; derived specializations live in separate leaves.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.BaseChange

/-- The canonical square of module pullbacks attached to a commutative square of ringed spaces. -/
@[stacks 02N7 "underived module pullback square"]
noncomputable def pullbackIso
    {X X' S S' : RingedSpace.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq g' f' f g) :
    pullback g ⋙ pullback f' ≅ pullback f ⋙ pullback g' :=
  (RingedSpace.Hom.pullbackCompIso f' g).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback sq.w.symm) ≪≫
      RingedSpace.Hom.pullbackCompIso g' f

/-- The canonical underived module base-change transformation attached to a commutative square
of ringed spaces. -/
@[stacks 02N7 "underived module base-change transformation"]
noncomputable def map
    {X X' S S' : RingedSpace.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq g' f' f g) :
    (pushforward f ⋙ pullback g) ⟶ (pullback g' ⋙ pushforward f') :=
  (mateEquiv
    (RingedSpace.Hom.pullbackPushforwardAdjunction f)
    (RingedSpace.Hom.pullbackPushforwardAdjunction f')
    (pullbackIso sq).hom).natTrans

/- The component formula is the ordinary mate computation used by the closed-subspace model.
It is kept next to the definition so that model maps do not have to unfold `mateEquiv`. -/
set_option backward.isDefEq.respectTransparency false in
theorem map_app
    {X X' S S' : RingedSpace.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq g' f' f g) (M : X.Modules) :
    (map sq).app M =
      (RingedSpace.Hom.pullbackPushforwardAdjunction f').unit.app
          ((RingedSpace.Hom.pullback g).obj
            ((RingedSpace.Hom.pushforward f).obj M)) ≫
        (RingedSpace.Hom.pushforward f').map
          ((pullbackIso sq).hom.app ((RingedSpace.Hom.pushforward f).obj M)) ≫
        (RingedSpace.Hom.pushforward f').map
          ((RingedSpace.Hom.pullback g').map
            ((RingedSpace.Hom.pullbackPushforwardAdjunction f).counit.app M)) := by
  let R := RingedSpace.Hom.pushforward f'
  let η := (RingedSpace.Hom.pullbackPushforwardAdjunction f').unit.app
    ((RingedSpace.Hom.pullback g).obj
      ((RingedSpace.Hom.pushforward f).obj M))
  let α := R.map ((pullbackIso sq).hom.app
    ((RingedSpace.Hom.pushforward f).obj M))
  let ε := R.map ((RingedSpace.Hom.pullback g').map
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).counit.app M))
  change (𝟙 _ ≫ η ≫ 𝟙 _ ≫ 𝟙 _ ≫ α ≫ 𝟙 _ ≫ 𝟙 _ ≫ ε ≫ 𝟙 _) = η ≫ α ≫ ε
  simp only [Category.id_comp, Category.comp_id]

end AlgebraicGeometry.RingedSpace.Hom.BaseChange
