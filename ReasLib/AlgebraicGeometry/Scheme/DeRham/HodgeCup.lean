module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeCupProduct

/-!
# Elementwise Hodge cup products

The morphism-level Hodge cup product on coefficient-module cohomology induces an elementwise
product of classes, after transporting the sum of natural cohomological degrees along the
canonical integer cast. Both the canonical product and an explicit tensor-comparison API are
available; ordinary homotopy localization is not assumed strong monoidal.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

/-- The elementwise Hodge cup product of two cohomology classes, with the sum of natural
degrees transported along the canonical integer cast. No strong monoidal structure on `Qh`
is required. -/
public noncomputable def hodgeCup (f : X ⟶ S)
    [derivedMonoidal : MonoidalCategory (coefficientDerived f)]
    [globalLaxMonoidal : (globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) {a b i j : ℕ}
    (x : hodgeCohomologyObject f a (i : ℤ))
    (y : hodgeCohomologyObject f b (j : ℤ)) :
    hodgeCohomologyObject f (a + b) ((i + j : ℕ) : ℤ) :=
  (eqToHom (congrArg (fun n : ℤ ↦ hodgeCohomologyObject f (a + b) n)
    (Nat.cast_add i j).symm)).hom
    ((@hodgeCupProductWith X S f derivedMonoidal globalLaxMonoidal
        T a b (i : ℤ) (j : ℤ)).hom
      (x ⊗ₜ[coefficientRing f] y))

/-- The elementwise Hodge cup product recovers the morphism-level product for the supplied
tensor model after transporting along the canonical integer cast of the sum of degrees. -/
public theorem hodgeCup_eq_canonical (f : X ⟶ S)
    [derivedMonoidal : MonoidalCategory (coefficientDerived f)]
    [globalLaxMonoidal : (globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) {a b i j : ℕ}
    (x : hodgeCohomologyObject f a (i : ℤ))
    (y : hodgeCohomologyObject f b (j : ℤ)) :
    (eqToHom (congrArg (fun n : ℤ ↦ hodgeCohomologyObject f (a + b) n)
      (Nat.cast_add i j))).hom (hodgeCup f T x y) =
        (@hodgeCupProductWith X S f derivedMonoidal globalLaxMonoidal
          T a b (i : ℤ) (j : ℤ)).hom
          (x ⊗ₜ[coefficientRing f] y) := by
  simp only [hodgeCup, ← ModuleCat.comp_apply, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The elementwise canonical Hodge cup product. All tensor and sections constructions
are fixed by the owner; callers supply only the morphism and the two classes. -/
public noncomputable def canonicalHodgeCup (f : X ⟶ S) {a b i j : ℕ}
    (x : hodgeCohomologyObject f a (i : ℤ))
    (y : hodgeCohomologyObject f b (j : ℤ)) :
    hodgeCohomologyObject f (a + b) ((i + j : ℕ) : ℤ) :=
  (eqToHom (congrArg (fun n : ℤ ↦ hodgeCohomologyObject f (a + b) n)
    (Nat.cast_add i j).symm)).hom
    ((canonicalHodgeCupProduct f a b (i : ℤ) (j : ℤ)).hom
      (x ⊗ₜ[coefficientRing f] y))

/-- Removing the natural-degree transport recovers the canonical morphism-level cup. -/
public theorem canonicalHodgeCup_eq (f : X ⟶ S) {a b i j : ℕ}
    (x : hodgeCohomologyObject f a (i : ℤ))
    (y : hodgeCohomologyObject f b (j : ℤ)) :
    (eqToHom (congrArg (fun n : ℤ ↦ hodgeCohomologyObject f (a + b) n)
      (Nat.cast_add i j))).hom (canonicalHodgeCup f x y) =
        (canonicalHodgeCupProduct f a b (i : ℤ) (j : ℤ)).hom
          (x ⊗ₜ[coefficientRing f] y) := by
  simp only [canonicalHodgeCup, ← ModuleCat.comp_apply, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

end AlgebraicGeometry.Scheme.DeRham
