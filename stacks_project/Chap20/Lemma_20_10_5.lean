module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveResolution
import StacksCheckRecall

@[expose] public section

/- Lemma 20.10.5 (Tag 01EN): for a covering family, Cech cohomology is the universal delta
functor and agrees with the right derived functors of its degree-zero branch. The reusable owner
has a stronger cover-independent core; this recall keeps the source's `CoversTop` hypothesis in
the public chapter-facing entry. The complex comparison is a roof through a total complex, so the
chapter deliberately recalls the derived comparison rather than claiming a direct chain map. -/

open CategoryTheory
open SheafOfModules.RingedSite.Cech

@[stacks 01EN] #check @deltaFunctor_isUniversal_of_coversTop
@[stacks 01EN] #check @degreeZero
@[stacks 01EN] #check @rightDerived
@[stacks 01EN] #check @derivedDeltaFunctor
@[stacks 01EN] #check @zeroIso
@[stacks 01EN] #check @zeroIso_hom
@[stacks 01EN] #check @zeroIso_unit_inv_id
@[stacks 01EN] #check @zeroIso_inv_unit_id
@[stacks 01EN] #check @canonicalZeroIso
@[stacks 01EN] #check @canonicalZeroIso_hom
@[stacks 01EN] #check @canonicalZeroIso_unit_inv_id
@[stacks 01EN] #check @canonicalZeroIso_inv_unit_id
@[stacks 01EN] #check @canonicalDeltaIso
@[stacks 01EN] #check @canonicalDegreeIso

/- The injective-resolution computation remains the generic owner used by the total-complex roof. -/
#check @CategoryTheory.InjectiveResolution.isoRightDerivedObj

/- Verify the canonical zero comparison at the source-facing covering specialization. -/
section CoverComparison

universe u v w d

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Sheaf J RingCat.{w}) (U : C) [Limits.HasFiniteProducts (Over U)]
  {ι : Type w} (family : ι → Over U)
  [EnoughInjectives (PresheafOfModules.{w} 𝒪.obj)]
  [HasDerivedCategory.{d} (PresheafOfModules.{w} 𝒪.obj)]
  [HasDerivedCategory.{d} (ModuleCat.{w} (𝒪.obj.obj (Opposite.op U)))]

example (_hcover : (J.over U).CoversTop family) :
    Functor.RightDerived.Bounded.zero (degreeZero 𝒪 U family) ≫
        (Functor.RightDerived.cohomological.degreeIso
          (rightDerived 𝒪 U family) 0).inv ≫
        (canonicalZeroIso 𝒪 U family).inv = 𝟙 _ :=
  canonicalZeroIso_unit_inv_id 𝒪 U family

example (_hcover : (J.over U).CoversTop family) :
    (Functor.RightDerived.cohomological.degreeIso
        (rightDerived 𝒪 U family) 0).inv ≫
        (canonicalZeroIso 𝒪 U family).inv ≫
        Functor.RightDerived.Bounded.zero (degreeZero 𝒪 U family) = 𝟙 _ :=
  canonicalZeroIso_inv_unit_id 𝒪 U family

end CoverComparison
