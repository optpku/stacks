module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace WeilCohomology.MotivicRealization

/- Compatibility bridge for the motivic-realization classical core. -/
#check (WeilCohomology.MotivicRealization.existsClassicalCore :
    ∀ {k : Type u} [Field k] [IsAlgClosed k]
      {F : Type v} [Field F] [CharZero F]
      (G : CategoryTheory.Idempotents.Karoubi
        (AlgebraicGeometry.Correspondence.GradedCategory k) ⥤
          GradedObject ℤ (ModuleCat F))
      [G.Linear ℚ] [G.Monoidal],
      IsKoszulBraided G →
        (∀ i : ℤ, i ≠ -2 →
          IsZero ((G.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1)) i)) →
        Nonempty (ClassicalCore G))

end WeilCohomology.MotivicRealization
