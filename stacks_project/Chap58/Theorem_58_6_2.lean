module

public import Mathlib.CategoryTheory.CatCommSq
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import stacks_project.Chap58.Theorem_58_6_2_Fiber
public import stacks_project.Chap58.Theorem_58_6_2_InducedHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

universe u

/-!
This source-facing file owns no chapter-level compatibility declarations.
The equivalence, base-point change, and induced homomorphism are owned by the
namespaced `AlgebraicGeometry.Scheme.GeometricPoint` API.
-/

#check @GeometricPoint.fiberAction
#check @GeometricPoint.autEquiv

section

variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)

/- Source numbering: Stacks 0BND has three clauses. Letters below denote facade subdivisions
of a source clause, not additional source clauses. -/

/- Theorem 58.6.2, Stacks 0BND (1): equivalence with finite continuous actions. -/
@[stacks 0BND] #check
  (CategoryTheory.PreGaloisCategory.functorToContAction_isEquivalence
    (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar) :
    (AlgebraicGeometry.Scheme.GeometricPoint.fiberAction xbar).IsEquivalence)

end

/- Theorem 58.6.2, Stacks 0BND (2a): existence of a fiber-functor isomorphism. -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.existsIso_finiteFiber :
    ∀ {X : Scheme.{u}} [ConnectedSpace X] (xbar xbar' : GeometricPoint X),
      Nonempty (GeometricPoint.finiteFiber xbar ≅ GeometricPoint.finiteFiber xbar'))

/- Theorem 58.6.2, Stacks 0BND (2b): the induced base-point-change isomorphism. -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.autEquiv :
    ∀ {X : Scheme.{u}} [ConnectedSpace X] {xbar xbar' : GeometricPoint X},
      (GeometricPoint.finiteFiber xbar ≅ GeometricPoint.finiteFiber xbar') →
        Aut (GeometricPoint.finiteFiber xbar) ≃ₜ*
          Aut (GeometricPoint.finiteFiber xbar'))

/- Theorem 58.6.2, Stacks 0BND (2c): independence up to inner conjugation. -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.autEquiv_conj :
    ∀ {X : Scheme.{u}} [ConnectedSpace X]
      {xbar xbar' : GeometricPoint X}
      (t t' : GeometricPoint.finiteFiber xbar ≅ GeometricPoint.finiteFiber xbar'),
      ∃ g : Aut (GeometricPoint.finiteFiber xbar'), ∀ σ : Aut (GeometricPoint.finiteFiber xbar),
        GeometricPoint.autEquiv t' σ = g * GeometricPoint.autEquiv t σ * g⁻¹)

/- Theorem 58.6.2, Stacks 0BND (3a): the canonical induced continuous homomorphism. -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.fundamentalGroupMap :
    ∀ {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
      (f : X ⟶ Y) (xbar : GeometricPoint X),
      Aut (GeometricPoint.finiteFiber xbar) →ₜ*
        Aut (GeometricPoint.finiteFiber (GeometricPoint.map xbar f)))

/- Theorem 58.6.2, Stacks 0BND (3b): compatibility with finite étale base change. -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.fundamentalGroupMap_catCommSq :
    ∀ {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
      (f : X ⟶ Y) (xbar : GeometricPoint X),
      Nonempty (CatCommSq (finiteEtaleBaseChange f)
        (GeometricPoint.fiberAction (GeometricPoint.map xbar f))
        (GeometricPoint.fiberAction xbar)
        (GeometricPoint.fundamentalGroupRestriction f xbar)))

/- Theorem 58.6.2, Stacks 0BND (2d): compatibility with the equivalences in (1). -/
@[stacks 0BND] #check   (AlgebraicGeometry.Scheme.GeometricPoint.autEquiv_catCommSq :
    ∀ {X : Scheme.{u}} [ConnectedSpace X]
      {xbar xbar' : GeometricPoint X}
      (t : GeometricPoint.finiteFiber xbar ≅ GeometricPoint.finiteFiber xbar'),
      Nonempty (CatCommSq (𝟭 (FiniteEtale X))
        (GeometricPoint.fiberAction xbar') (GeometricPoint.fiberAction xbar)
        (ContAction.res FintypeCat (GeometricPoint.autHom t))))
