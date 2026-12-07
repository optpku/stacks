module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.SpaceComparison
public import stacks_project.Chap96.Lemma_96_14_2_Restriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

/- Lemma 96.14.2. Let S be a scheme and let X over (Sch/S)_fppf be a
category fibred in groupoids represented by an algebraic space F. Restriction
of quasi-coherent modules to F_étale is an equivalence, with specified
quasi-inverse π_F^*, compatible with pullback along all morphisms between
such represented categories. -/
@[stacks 0GQD] #check (AlgebraicGeometry.GroupoidsOver.QCoh.restrictEquivalence :
  ∀ {S : Scheme.{u}} {F : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : F.toGroupoids ≌ X), QCoh X ≌ AlgebraicSpace.QCoh F)

#check (AlgebraicGeometry.GroupoidsOver.QCoh.restrictPullbackIso :
  ∀ {S : Scheme.{u}} {F G : AlgebraicSpace S} {X Y : GroupoidsOver S}
    (eX : F.toGroupoids ≌ X) (eY : G.toGroupoids ≌ Y) (f : X ⟶ Y),
    QCoh.pullback f ⋙ QCoh.restrict eX ≅
      QCoh.restrict eY ⋙ AlgebraicSpace.QCoh.pullback
        (moduleComparisonSpaceMorphism f eX eY))

