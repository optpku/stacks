module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A derived `𝒪_X`-module restricts to an intrinsic dualizing complex on the affine open `U`
when its pullback to `Spec Γ(X, U)` is isomorphic to an intrinsic dualizing complex. -/
def IsDualizingOnAffine {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : RingedSpace.ModuleDerived X.toRingedSpace) (U : X.affineOpens) : Prop :=
  ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
    @DerivedCategory.IsDualizing Γ(X, U) inferInstance
      (IsLocallyNoetherian.component_noetherian U) ω ∧
      IsIsomorphic
        ((RingedSpace.modulePullbackDerived U.2.fromSpec.toShHom).obj K)
        ((affineDerivedTilde Γ(X, U)).obj ω)

/-- A derived `𝒪_X`-module on a locally Noetherian scheme is a dualizing complex when it is
dualizing on every affine open. -/
def IsDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : RingedSpace.ModuleDerived X.toRingedSpace) : Prop :=
  ∀ U : X.affineOpens, IsDualizingOnAffine K U

namespace IsDualizingComplex

/-- On a locally Noetherian scheme, the affine-intrinsic notion together with a
global finite injective-dimension bound agrees with the canonical K-flat tensor notion.  The
explicit `monoidalCategory` owner prevents this comparison from being made for an arbitrary
transported monoidal structure. -/
theorem iff_canonicalModuleDerived
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)) :
    (Scheme.IsDualizingComplex K ∧ DerivedCategory.HasFiniteInjectiveDimension K) ↔
      @RingedSpace.ModuleDerived.IsDualizingComplex X.toRingedSpace K
        (RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace) H := sorry

end IsDualizingComplex

/-- For a locally Noetherian scheme, affine-local dualizingness is equivalent to dualizingness on
the members of an affine open covering. -/
theorem isDualizingOnAffine_iff_exists_cover {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : RingedSpace.ModuleDerived X.toRingedSpace) :
    (∀ U : X.affineOpens, IsDualizingOnAffine K U) ↔
      ∃ (ι : Type u) (U : ι → X.affineOpens),
        (⨆ i, (U i : X.Opens)) = ⊤ ∧ ∀ i, IsDualizingOnAffine K (U i) := sorry

end AlgebraicGeometry.Scheme
