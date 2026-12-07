module

public import ReasLib.CategoryTheory.Filtration.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Filtrations with invertible quotients

This module records finite filtrations of scheme modules whose successive
quotients are invertible.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module has an invertible-quotient filtration if it admits a finite filtration from
the zero subobject to the whole module and every successive cokernel quotient is invertible. -/
abbrev HasInvertibleQuotientFiltration (E : X.Modules) : Prop :=
  CategoryTheory.HasInvertibleQuotientFiltration E

/-- A scheme module has an invertible-quotient filtration of length `r` if it admits a
`RelSeries` of exactly that length from the zero subobject to the whole module, with invertible
successive cokernels. -/
abbrev HasInvertibleQuotientFiltrationOfLength (r : ℕ) (E : X.Modules) : Prop :=
  CategoryTheory.HasInvertibleQuotientFiltrationOfLength r E

/-- A prescribed-length invertible-quotient filtration is exactly a `RelSeries` of that length
from the zero subobject to the whole module with invertible successive cokernels. -/
theorem hasInvertibleQuotientFiltrationOfLength_iff (r : ℕ) (E : X.Modules) :
    HasInvertibleQuotientFiltrationOfLength r E ↔
      ∃ s : RelSeries {FG : Subobject E × Subobject E |
          ∃ hFG : FG.1 ≤ FG.2,
            Invertible (cokernel (Subobject.ofLE FG.1 FG.2 hFG))},
        s.length = r ∧ s.head = ⊥ ∧ s.last = ⊤ :=
  CategoryTheory.hasInvertibleQuotientFiltrationOfLength_iff r E

/-- Forgetting the length of a prescribed invertible-quotient filtration gives an
invertible-quotient filtration. -/
theorem HasInvertibleQuotientFiltrationOfLength.toHasInvertibleQuotientFiltration
    {r : ℕ} {E : X.Modules} (h : HasInvertibleQuotientFiltrationOfLength r E) :
    HasInvertibleQuotientFiltration E :=
  CategoryTheory.HasInvertibleQuotientFiltrationOfLength.toHasInvertibleQuotientFiltration h

end AlgebraicGeometry.Scheme.Modules
