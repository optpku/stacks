module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Thickening.Equivalence

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Inverse transport of morphisms and isomorphisms for thickening base change.
This uses the proved local ring lifting and scheme gluing theorem, independently of the
object-lifting assertion below. Its `preimage` and `preimageIso` carry the standard
`map_preimage`, `preimage_map`, identity and composition computation rules. -/
noncomputable def smallEtalePullbackFullyFaithfulOfIsThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i] :
    (smallEtalePullback i).FullyFaithful := by
  letI : (smallEtalePullback i).Full := Etale.etaleOverPullback_full_of_isThickening i
  letI : (smallEtalePullback i).Faithful := Etale.etaleOverPullback_faithful_of_isThickening i
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- For a thickening `i : S₀ ⟶ S`, base change induces an equivalence from schemes
étale over `S` to schemes étale over `S₀`. -/
instance smallEtalePullback_isEquivalence_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i] :
    (smallEtalePullback i).IsEquivalence := etaleOverPullbackLift_isEquivalence i

end AlgebraicGeometry.Scheme
