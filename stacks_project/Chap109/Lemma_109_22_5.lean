module

public import ReasLib.AlgebraicGeometry.Curve.StableOfGenus
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open Scheme.DerivedQCoh.ProperDualizingComplex
open SheafOfModules
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 109.22.5: the stable stack decomposes into clopen genus pieces
indexed by `g ≥ 2`, characterized by stability and the rank of `R¹ f_* 𝒪`.
The field-valued points have the two standard geometric characterizations. -/
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

@[stacks 0E78] #check stableOfGenus_eq_inf_ofGenus
@[stacks 0E78] #check stableOfGenus_iff_isStableFamily
@[stacks 0E78] #check exists_stableOfGenus_clopen_decomposition
@[stacks 0E78] #check classifying_factorsThrough_stableOfGenus_iff
@[stacks 0E78] #check classifying_factorsThrough_stableOfGenus_iff_scheme
@[stacks 0E78] #check classifying_factorsThrough_stableOfGenus_iff_scheme_dualizing

@[stacks 0E78] #check (AlgebraicGeometry.exists_isStableFamilyOfGenus_iff :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1),
    isStableCurve X ↔ ∃ g : ℕ, IsStableFamilyOfGenus (g + 2) X.hom)

#check (AlgebraicGeometry.eq_of_isStableFamilyOfGenus :
  ∀ {X S : Scheme.{u}} [Nonempty S] {f : X ⟶ S} {g g' : ℕ},
    IsStableFamilyOfGenus g f → IsStableFamilyOfGenus g' f → g = g')

#check (AlgebraicGeometry.isStableFamilyOfGenus_iff_atWorstNodal_genus :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g),
    IsStableFamilyOfGenus g X.hom ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            ¬ Nonempty (RationalTail X) ∧ ¬ Nonempty (RationalBridge X))

#check (AlgebraicGeometry.isStableFamilyOfGenus_iff_curveDualizingModule_isAmple :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g),
    IsStableFamilyOfGenus g X.hom ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            Scheme.Modules.isAmpleObject (curveDualizingModule X.hom))
