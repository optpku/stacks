module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents

universe u

namespace ChowMotive

/-- Every object of the category of rational Chow motives over a field admits a left dual. -/
theorem isLeftDualizable {k : Type u} [Field k]
    (M : Karoubi (AlgebraicGeometry.Correspondence.GradedCategory k)) :
    CategoryTheory.IsLeftDualizable M := sorry

end ChowMotive
