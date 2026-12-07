module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImageStalk
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (s : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk s.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh]
variable (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)

#check (AlgebraicGeometry.Scheme.Etale.henselizedFiber f s Rsh : Scheme.{u})

#check (AlgebraicGeometry.Scheme.Etale.henselizedFiber_def f s Rsh :
  henselizedFiber f s Rsh = pullback f (strictHenselizationMap S s Rsh))

#check (AlgebraicGeometry.Scheme.Etale.henselizedFiberToX f s Rsh :
  henselizedFiber f s Rsh ⟶ X)

#check (AlgebraicGeometry.Scheme.Etale.henselizedFiberToX_def f s Rsh :
  henselizedFiberToX f s Rsh = pullback.fst f (strictHenselizationMap S s Rsh))

#check (henselizedFiberModelIso f s Rsh model :
  henselizedFiber f s Rsh ≅ henselizedFiber f s (etaleLocalRing S s))

#check (henselizedFiberModelIso_hom_toX f s Rsh model :
  (henselizedFiberModelIso f s Rsh model).hom ≫
      henselizedFiberToX f s (etaleLocalRing S s) = henselizedFiberToX f s Rsh)

/- Theorem 59.53.1: the strict henselization is pointed by the selected
geometric point. The canonical map is induced by neighborhood restrictions;
the underived and integer-degree versions are cohomology of this same map.
The sheaf version regards its coefficient sheaf as a complex in degree zero. -/
#check (henselizationModelNeighborhood s Rsh model :
  StrictHenselianNeighborhood s (strictHenselizationMap S s Rsh))

#check derivedPushforwardStalkComparison f s Rsh model
#check derivedHigherDirectImageStalkComparison f s Rsh model
#check higherDirectImageStrictHenselianComparison f s Rsh model

@[stacks 03Q9] #check
  (higherDirectImage_stalk_eq_etaleCohomology f s Rsh model :
    ∀ [QuasiCompact f] [QuasiSeparated f]
      (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ),
    IsIso (higherDirectImageStrictHenselianComparison f s Rsh model F n))

#check
  (derivedHigherDirectImage_stalk_eq_etaleCohomology f s Rsh model :
    ∀ [QuasiCompact f] [QuasiSeparated f]
      (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
      (n : ℤ),
    IsIso (derivedHigherDirectImageStalkComparison f s Rsh model K.obj n))

#check
  (derivedPushforward_stalk_eq_derivedGlobalSections f s Rsh model :
    ∀ [QuasiCompact f] [QuasiSeparated f]
      (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})),
    IsIso (derivedPushforwardStalkComparison f s Rsh model K.obj))

end AlgebraicGeometry.Scheme.Etale

end
