module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleCriterion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SmoothOnSchemes
public import ReasLib.AlgebraicGeometry.EllipticCurve.Moduli
public import ReasLib.AlgebraicGeometry.EllipticCurve.FiberProduct

/-!
# Algebraic-stack condition for the moduli of elliptic curves

The condition consists of étale descent, a scheme-representable diagonal,
and a smooth surjective scheme atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.EllipticCurve.Moduli

/-- A 1-morphism `S ⟶ M_{1,1}` is surjective on schemes when every scheme
representing a 2-fibre product with a test morphism `S' ⟶ M_{1,1}` has
surjective projection `S ×_{M_{1,1}} S' ⟶ S'`. -/
def surjectiveOnSchemes {U : Over specInt.{u}}
    (p : GroupoidsOver.slice U ⟶ moduli.{u}) : Prop :=
  ∀ ⦃S' : Over specInt.{u}⦄ (g : GroupoidsOver.slice S' ⟶ moduli.{u})
    (W : Over specInt.{u}) (π : W ⟶ S'),
    Groupoids.Hom.RepresentsSchemeBaseChange p g W π →
      AlgebraicGeometry.Surjective π.left

/-- Unfold scheme-level surjectivity of a 1-morphism into `M_{1,1}` to the
representing-projection criterion. -/
theorem surjectiveOnSchemes_iff {U : Over specInt.{u}}
    (p : GroupoidsOver.slice U ⟶ moduli.{u}) :
    surjectiveOnSchemes p ↔
      ∀ ⦃S' : Over specInt.{u}⦄ (g : GroupoidsOver.slice S' ⟶ moduli.{u})
        (W : Over specInt.{u}) (π : W ⟶ S'),
        Groupoids.Hom.RepresentsSchemeBaseChange p g W π →
          AlgebraicGeometry.Surjective π.left := Iff.rfl

/-- Scheme surjectivity supplies the shared property when the tested fibre
products have scheme models. Representability is essential: the scheme test
alone could otherwise be vacuous. -/
theorem surjectiveOnSchemes.toSurjective {U : Over specInt.{u}}
    {p : GroupoidsOver.slice U ⟶ moduli.{u}}
    (h : surjectiveOnSchemes p)
    (hrep : FiberedCategoryOver.Groupoids.relativelyRepresentable p) :
    Groupoids.Hom.Surjective p := by
  letI : MorphismProperty.RespectsIso (@AlgebraicSpace.Surjective specInt.{u}) := by
    apply MorphismProperty.respectsIso_of_isStableUnderComposition
    intro X Y i hi
    letI : IsIso i := hi
    infer_instance
  refine ⟨Groupoids.Hom.relativelyRepresentable_toSpaces hrep, ?_⟩
  apply (Groupoids.Hom.has.iff_schemeBaseChanges
    (@AlgebraicSpace.Surjective specInt.{u}) hrep).mpr
  intro S' g W π hπ
  exact (AlgebraicSpace.surjective_ofOverMap_iff π).mpr (h g W π hπ)

/-- The moduli stack `M_{1,1}` is an algebraic stack in the introductory sense
when it has descent for objects in the étale topology on `Sch`, the key fact
holds, and it admits a surjective smooth morphism from a scheme. -/
def IsAlgebraicStack : Prop :=
  IsStack.InGroupoids (Scheme.etaleTopology.over specInt.{u}) moduli.{u}.p ∧
    FiberedCategoryOver.Groupoids.relativelyRepresentable
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} moduli.{u}) ∧
      ∃ (U : Over specInt.{u}) (p : GroupoidsOver.slice U ⟶ moduli.{u}),
        Groupoids.Hom.SmoothOnSchemes p ∧
          ∀ ⦃S' : Over specInt.{u}⦄ (g : GroupoidsOver.slice S' ⟶ moduli.{u})
            (W : Over specInt.{u}) (π : W ⟶ S'),
            Groupoids.Hom.RepresentsSchemeBaseChange p g W π →
              AlgebraicGeometry.Surjective π.left

/-- The three defining clauses of the introductory algebraic-stack condition on
`M_{1,1}`. -/
theorem IsAlgebraicStack.spec (h : IsAlgebraicStack.{u}) :
    IsStack.InGroupoids (Scheme.etaleTopology.over specInt.{u}) moduli.{u}.p ∧
      FiberedCategoryOver.Groupoids.relativelyRepresentable
          (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} moduli.{u}) ∧
        ∃ (U : Over specInt.{u}) (p : GroupoidsOver.slice U ⟶ moduli.{u}),
          Groupoids.Hom.SmoothOnSchemes p ∧
            ∀ ⦃S' : Over specInt.{u}⦄ (g : GroupoidsOver.slice S' ⟶ moduli.{u})
              (W : Over specInt.{u}) (π : W ⟶ S'),
              Groupoids.Hom.RepresentsSchemeBaseChange p g W π →
                AlgebraicGeometry.Surjective π.left := h

/-- The introductory algebraic-stack condition on `M_{1,1}` is equivalent to
étale descent for objects, the key fact, and a surjective smooth scheme
atlas. -/
theorem IsAlgebraicStack.iff :
    IsAlgebraicStack.{u} ↔
      IsStack.InGroupoids (Scheme.etaleTopology.over specInt.{u}) moduli.{u}.p ∧
        FiberedCategoryOver.Groupoids.relativelyRepresentable
            (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} moduli.{u}) ∧
          ∃ (U : Over specInt.{u}) (p : GroupoidsOver.slice U ⟶ moduli.{u}),
            Groupoids.Hom.SmoothOnSchemes p ∧
              ∀ ⦃S' : Over specInt.{u}⦄ (g : GroupoidsOver.slice S' ⟶ moduli.{u})
                (W : Over specInt.{u}) (π : W ⟶ S'),
                Groupoids.Hom.RepresentsSchemeBaseChange p g W π →
                  AlgebraicGeometry.Surjective π.left := Iff.rfl

/-- The moduli stack of elliptic curves satisfies the three clauses of the
introductory algebraic-stack definition (Stacks, Tag `072R`).

The descent clause is the effective étale descent for elliptic curves; the
diagonal clause is the representability of the fibre-product functor, and the
atlas clause is supplied by the universal Weierstrass family. -/
theorem isAlgebraicStack : IsAlgebraicStack.{u} := sorry

/-- The introductory algebraicity predicate packages into the shared
`AlgebraicGeometry.AlgebraicStack` class.  The conversion includes the change
from scheme representatives to algebraic-space representatives and the
scheme-level smooth/surjective tests to their shared morphism properties. -/
theorem IsAlgebraicStack.toAlgebraicStack (h : IsAlgebraicStack.{u}) :
    AlgebraicGeometry.AlgebraicStack moduli.{u} := by
  rcases h with ⟨het, hΔ, U, p, hsm, hsurj⟩
  letI := het
  letI := hsm
  letI : Groupoids.Hom.Smooth p := Groupoids.Hom.SmoothOnSchemes.toSmooth p
  letI : Groupoids.Hom.Surjective p :=
    surjectiveOnSchemes.toSurjective hsurj hsm.representable
  exact AlgebraicGeometry.AlgebraicStack.of_etale_smooth_surjective
    (Groupoids.Hom.relativelyRepresentable_toSpaces hΔ) p

/-- The shared algebraic-stack instance for the moduli stack of elliptic curves. -/
instance instAlgebraicStack : AlgebraicGeometry.AlgebraicStack moduli.{u} :=
  IsAlgebraicStack.toAlgebraicStack isAlgebraicStack

/-- The key fact at the stack layer is equivalent to representability of the
fibre-product functor of any two geometric elliptic curves. -/
theorem keyFact_iff :
    FiberedCategoryOver.Groupoids.relativelyRepresentable
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} moduli.{u}) ↔
      ∀ {S S' : Scheme.{u}} (E : Over S) (zero : S ⟶ E.left)
        (E' : Over S') (zero' : S' ⟶ E'.left)
        [IsEllipticCurve E zero] [IsEllipticCurve E' zero'],
        (functor E zero E' zero').IsRepresentable := sorry

end AlgebraicGeometry.EllipticCurve.Moduli
