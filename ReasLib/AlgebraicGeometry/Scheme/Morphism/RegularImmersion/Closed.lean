module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsRegularClosedImmersion

/-- Every regular closed immersion is a regular immersion. -/
instance toIsRegularImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsRegularClosedImmersion i] : IsRegularImmersion i := sorry

end AlgebraicGeometry.IsRegularClosedImmersion

namespace AlgebraicGeometry.IsRegularImmersion

/-- A regular immersion which is closed is a regular closed immersion. -/
instance toIsRegularClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [IsRegularImmersion i] : IsRegularClosedImmersion i := sorry

end AlgebraicGeometry.IsRegularImmersion

namespace AlgebraicGeometry.IsKoszulRegularClosedImmersion

/-- Every Koszul-regular closed immersion is a Koszul-regular immersion. -/
instance toIsKoszulRegularImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsKoszulRegularClosedImmersion i] : IsKoszulRegularImmersion i := sorry

end AlgebraicGeometry.IsKoszulRegularClosedImmersion

namespace AlgebraicGeometry.IsKoszulRegularImmersion

/-- A Koszul-regular immersion which is closed is a Koszul-regular closed immersion. -/
instance toIsKoszulRegularClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [IsKoszulRegularImmersion i] : IsKoszulRegularClosedImmersion i := sorry

end AlgebraicGeometry.IsKoszulRegularImmersion

namespace AlgebraicGeometry.IsH1RegularClosedImmersion

/-- Every `H₁`-regular closed immersion is an `H₁`-regular immersion. -/
instance toIsH1RegularImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsH1RegularClosedImmersion i] : IsH1RegularImmersion i := sorry

end AlgebraicGeometry.IsH1RegularClosedImmersion

namespace AlgebraicGeometry.IsH1RegularImmersion

/-- An `H₁`-regular immersion which is closed is an `H₁`-regular closed immersion. -/
instance toIsH1RegularClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [IsH1RegularImmersion i] : IsH1RegularClosedImmersion i := sorry

end AlgebraicGeometry.IsH1RegularImmersion

namespace AlgebraicGeometry.IsQuasiRegularClosedImmersion

/-- Every quasi-regular closed immersion is a quasi-regular immersion. -/
instance toIsQuasiRegularImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsQuasiRegularClosedImmersion i] : IsQuasiRegularImmersion i := sorry

end AlgebraicGeometry.IsQuasiRegularClosedImmersion

namespace AlgebraicGeometry.IsQuasiRegularImmersion

/-- A quasi-regular immersion which is closed is a quasi-regular closed immersion. -/
instance toIsQuasiRegularClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [IsQuasiRegularImmersion i] : IsQuasiRegularClosedImmersion i := sorry

end AlgebraicGeometry.IsQuasiRegularImmersion
