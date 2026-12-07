module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import stacks_project.Chap42.Situation_42_7_1
public import stacks_project.Chap42.Remark_42_35_5_Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/- Definition 42.59.4: a morphism has a Gysin map exactly when it factors as an
immersion followed by a smooth morphism. -/
@[stacks 0FF3] #check
  (AlgebraicGeometry.BivariantClass.HasGysinMap.iff_exists :
    ∀ {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y),
      AlgebraicGeometry.BivariantClass.HasGysinMap f ↔
        ∃ (middle : Over S) (i : X ⟶ middle) (g : middle ⟶ Y),
          IsImmersion i.left ∧ Smooth g.left ∧ i ≫ g = f)

/-- The Gysin coefficient of a supplied actual immersion--smooth factorization. The normal
virtual bundle and its Rees deformation are produced canonically; no model is an input. -/
def bivariantGysinClassOfActualFactorization
    {S : Scheme.{u}} [_root_.AlgebraicGeometry.UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y P : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType P.hom]
    (f : X ⟶ Y) [LocallyOfType RingHom.IsLocalCompleteIntersection f.left]
    (i : X ⟶ P) (g : P ⟶ Y) [IsImmersion i.left] [Smooth g.left]
    (hfac : i ≫ g = f) (p : ℤ) : BivariantClass δ f p :=
  Gysin.canonicalFactorizationClassDegree δ f i g hfac p

/-- The canonical Gysin family is exposed by existence and uniqueness.  Its defining
proposition quantifies over every regular-immersion--smooth realization, so this facade does not
select a factorization, a deformation, or arbitrary bivariant classes. -/
theorem bivariantGysinClassOfFactorization
    {S : Scheme.{u}} [_root_.AlgebraicGeometry.UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [LocallyOfType RingHom.IsLocalCompleteIntersection f.left]
    (hf : HasGysinMap f) :
    ∃! F : (p : ℤ) → BivariantClass δ f p, Gysin.IsCanonicalGysinFamily δ f F :=
  Gysin.existsUnique_canonicalGysinFamily δ f hf

end AlgebraicGeometry.BivariantClass
