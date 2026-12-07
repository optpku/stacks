module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback.DimensionLocus

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle Gysin

/-- For a flat local complete intersection morphism with an immersion–smooth
factorization, the canonical Gysin coefficients equal flat pullback in every integer degree.
The normal-sheaf biduality and Rees deformation are produced by the canonical entry. -/
theorem gysin_eq_flatPullback
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [LocallyOfType RingHom.IsLocalCompleteIntersection f.left]
    [Flat f.left] {P : Over S} [LocallyOfFiniteType P.hom]
    (i : X ⟶ P) (g : P ⟶ Y) [IsImmersion i.left] [hg : Smooth g.left]
    (hfac : i ≫ g = f) :
    (fun p : ℤ ↦ Gysin.canonicalFactorizationClassDegree δ f i g hfac p) =
      (fun p : ℤ ↦ flatPullbackDegree δ f p) := sorry

end AlgebraicGeometry.BivariantClass
