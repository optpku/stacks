module

public import ReasLib.CategoryTheory.Filtration.FiniteProjective

/-!
# Filtered finite projective objects

The filtered finite-projectivity predicate and its canonical instances are
available from their shared mathematical owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DecreasingFilteredObject
open scoped ZeroObject DecreasingFilteredObject.Finite

universe u v

variable {R : Type u} [Ring R]

#check (CategoryTheory.DecreasingFilteredObject.IsFilteredFiniteProjective :
    DecreasingFilteredObject (ModuleCat.{v} R) → Prop)

#check (CategoryTheory.DecreasingFilteredObject.isFilteredFiniteProjective_iff :
    ∀ {P : DecreasingFilteredObject (ModuleCat.{v} R)},
      IsFilteredFiniteProjective P ↔ ∀ p, Module.FiniteProjective R (P.gradedPiece p))

#check (CategoryTheory.DecreasingFilteredObject.IsFilteredFiniteProjective.of_iso :
    ∀ {P Q : DecreasingFilteredObject (ModuleCat.{v} R)}
      (e : P ≅ Q) (hQ : IsFilteredFiniteProjective Q),
      IsFilteredFiniteProjective P)

#check (CategoryTheory.DecreasingFilteredObject.instIsFilteredFiniteProjectiveZero :
    IsFilteredFiniteProjective (0 : DecreasingFilteredObject (ModuleCat.{v} R)))

#check (CategoryTheory.DecreasingFilteredObject.instFinite_gradedPiece :
    ∀ (P : DecreasingFilteredObject (ModuleCat.{v} R)) [IsFilteredFiniteProjective P] (p : ℤ),
      Module.Finite R (P.gradedPiece p))

#check (CategoryTheory.DecreasingFilteredObject.instProjective_gradedPiece :
    ∀ (P : DecreasingFilteredObject (ModuleCat.{v} R)) [IsFilteredFiniteProjective P] (p : ℤ),
      Module.Projective R (P.gradedPiece p))

#check (CategoryTheory.DecreasingFilteredObject.Finite.instFinite :
    ∀ (P : DecreasingFilteredObject.Finite.category (ModuleCat.{v} R))
      [IsFilteredFiniteProjective P.obj],
      Module.Finite R ((DecreasingFilteredObject.Finite.Forget.functor (ModuleCat.{v} R)).obj P))

#check (CategoryTheory.DecreasingFilteredObject.Finite.instProjective :
    ∀ (P : DecreasingFilteredObject.Finite.category (ModuleCat.{v} R))
      [IsFilteredFiniteProjective P.obj],
      Module.Projective R ((DecreasingFilteredObject.Finite.Forget.functor (ModuleCat.{v} R)).obj P))
