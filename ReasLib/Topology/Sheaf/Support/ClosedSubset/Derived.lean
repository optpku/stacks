module

public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Adjunction
public import ReasLib.Topology.Sheaf.Derived.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

/-!
# Derived sections of additive sheaves with closed support

The exact direct image and its derived right adjoint are fixed by the underived
closed-support adjunction. The right adjoint uses the existing cochain-derived
presentation, with the canonical uniqueness comparison from the K-injective model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace ComplexShape

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.Derived

variable {X : TopCat.{u}} (Z : Closeds X)

/-- Exact direct image of additive sheaves from a closed subspace. -/
abbrev pushforwardExact :
    (TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u} ⥤ₑ X.Sheaf AddCommGrpCat.{u} :=
  ExactFunctor.of (Sheaf.pushforward AddCommGrpCat.{u}
    (TopCat.subsetInclusion (Z : Set X)))

/-- Exact direct image on unbounded derived categories. -/
abbrev pushforward := (pushforwardExact Z).mapDerivedCategory

/-- The existing cochain-level total right-derived supported-sections functor. -/
abbrev sectionsWithSupport :
    DerivedCategory (X.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory ((TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u}) :=
  Functor.RightDerived.Cochain.functor
    (SectionsWithSupport.functor (C := AddCommGrpCat.{u}) Z.isClosed)

/-- Uniqueness of right derivation compares the K-injective and cochain presentations,
using their specified units, without selecting an unspecified isomorphism. -/
def rightModelIso :
    Functor.RightDerived.KInjective.functor
        (SectionsWithSupport.functor (C := AddCommGrpCat.{u}) Z.isClosed) ≅
      sectionsWithSupport Z := by
  let R := SectionsWithSupport.functor (C := AddCommGrpCat.{u}) Z.isClosed
  letI := Functor.RightDerived.KInjective.isRightDerived R
  exact Functor.rightDerivedUnique
    (RF := Functor.RightDerived.KInjective.functor R)
    (RF' := Functor.RightDerived.Cochain.functor R)
    (α := Functor.RightDerived.KInjective.unit R)
    (α'₂ := Functor.RightDerived.Cochain.unit R)
    (HomologicalComplex.quasiIso (X.Sheaf AddCommGrpCat.{u}) (up ℤ))

/-- The derived closed-support adjunction, normalized by the underived adjunction
and the canonical derived units. -/
def adjunction : pushforward Z ⊣ sectionsWithSupport Z :=
  (CategoryTheory.Adjunction.Derived.KInjective.adjunction
    (pushforwardExact Z)
    (SectionsWithSupport.functor (C := AddCommGrpCat.{u}) Z.isClosed)
    (SectionsWithSupport.adjunction (C := AddCommGrpCat.{u}) Z.isClosed)).ofNatIsoRight
      (rightModelIso Z)

/-- The derived support functor is additive, as the right adjoint of exact
additive closed direct image. -/
instance sectionsWithSupport_additive : (sectionsWithSupport Z).Additive :=
  (adjunction Z).right_adjoint_additive

end TopCat.Sheaf.ClosedSubset.Derived

end
