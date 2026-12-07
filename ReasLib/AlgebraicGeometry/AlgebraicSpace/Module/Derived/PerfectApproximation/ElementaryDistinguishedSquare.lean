module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PerfectApproximation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.LowerShriek.Adjunction

/-! # Perfect approximation along an elementary distinguished square -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.HasPerfectApproximation

/-- Extend a given local approximation map by zero and compose with the derived
adjunction counit. Both the source object and the map are specified by the local
map; no global approximation is selected from an existence theorem. -/
def elementaryExtensionHom
    {S : Scheme.{u}} {V X : AlgebraicSpace S} (f : V ⟶ X) [Etale f]
    {P : ModuleDerived V} {E : ModuleDerived X}
    (α : P ⟶ (Modules.restrictFunctorDerived f).obj E) :
    (Modules.lowerShriekDerived f).obj P ⟶ E :=
  (Modules.lowerShriekDerived f).map α ≫
    (Modules.lowerShriekDerivedAdjunction f).counit.app E

/-- The extension map is the map of lower shriek followed by its counit. -/
theorem elementaryExtensionHom_eq
    {S : Scheme.{u}} {V X : AlgebraicSpace S} (f : V ⟶ X) [Etale f]
    {P : ModuleDerived V} {E : ModuleDerived X}
    (α : P ⟶ (Modules.restrictFunctorDerived f).obj E) :
    elementaryExtensionHom f α =
      (Modules.lowerShriekDerived f).map α ≫
        (Modules.lowerShriekDerivedAdjunction f).counit.app E := rfl

/-- For a supported perfect local object in an elementary distinguished square,
extension by zero is perfect and supported on the original closed set. If the
given local map is an approximation and the target cohomology is supported there
from degree `m` onward, its explicit counit composite has the required cohomology
maps. This is a property of the specified object and map, not an existence claim. -/
theorem elementaryExtension_spec
    {S : Scheme.{u}} {U V X : AlgebraicSpace S} (j : U ⟶ X) (f : V ⟶ X)
    [Etale f] [IsElementaryDistinguishedSquare j f] (T : Closeds (Points X))
    (hT : (T : Set (Points X)) ⊆ (toOpenSubspace j f).pointsSetᶜ)
    (P : ModuleDerived V) (hP : ModuleDerived.IsPerfect P)
    (hPT : ModuleDerived.IsSupportedOn P
      (T.preimage (Points.continuous_map f) : Set (Points V)))
    (E : ModuleDerived X) (m : ℤ)
    (α : P ⟶ (Modules.restrictFunctorDerived f).obj E)
    (hα : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor (Modules V) i).map α))
    (hαm : Epi ((DerivedCategory.homologyFunctor (Modules V) m).map α))
    (hE : ∀ i : ℤ, m ≤ i →
      Modules.moduleSupportedOn (T : Set (Points X))
        ((DerivedCategory.homologyFunctor (Modules X) i).obj E)) :
    ModuleDerived.IsPerfect ((Modules.lowerShriekDerived f).obj P) ∧
      ModuleDerived.IsSupportedOn ((Modules.lowerShriekDerived f).obj P) T ∧
        (∀ i : ℤ, m < i →
          IsIso ((DerivedCategory.homologyFunctor (Modules X) i).map
            (elementaryExtensionHom f α))) ∧
        Epi ((DerivedCategory.homologyFunctor (Modules X) m).map
          (elementaryExtensionHom f α)) := sorry

/-- In an elementary distinguished square, perfect approximation on the étale
member implies perfect approximation on the whole space when the closed support
lies outside the open member and all cohomology sheaves in degrees at least `m`
are supported on that closed subset. -/
theorem of_isElementaryDistinguishedSquare
    {S : Scheme.{u}} {U V X : AlgebraicSpace S} (j : U ⟶ X) (f : V ⟶ X)
    [Etale f] [IsElementaryDistinguishedSquare j f] (T : Closeds (Points X))
    (hT : (T : Set (Points X)) ⊆ (toOpenSubspace j f).pointsSetᶜ) (E : DerivedQCoh X)
    (m : ℤ)
    (hV : HasPerfectApproximation (T.preimage (Points.continuous_map f))
      (DerivedQCoh.restrict f E) m)
    (hE : ∀ i : ℤ, m ≤ i →
      Modules.moduleSupportedOn (T : Set (Points X))
        ((DerivedCategory.homologyFunctor (Modules X) i).obj E.obj)) :
    HasPerfectApproximation T E m := by
  obtain ⟨P, hP, hPT, α, hα, hαm⟩ := hV
  obtain ⟨hperfect, hsupport, hiso, hepi⟩ :=
    elementaryExtension_spec j f T hT P hP hPT E.obj m α hα hαm hE
  exact ⟨(Modules.lowerShriekDerived f).obj P, hperfect, hsupport,
    elementaryExtensionHom f α, hiso, hepi⟩

end AlgebraicGeometry.AlgebraicSpace.HasPerfectApproximation
