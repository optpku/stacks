module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Reconstruction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
universe u

/- Lemma 66.27.2: the scheme-localization conjugate of the small étale morphism
is two-isomorphic to localization at the sheaf parameter of the commutative square. -/
@[stacks 04M5] #check (AlgebraicGeometry.AlgebraicSpace.etaleRelocalizeIso :
  ∀ {S : Scheme.{u}} {U V : Over S} {X Y : AlgebraicSpace S}
    (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
    [Etale p] [Etale q] (hcomm : p ≫ f = g ≫ q),
    @RingedSite.ToposHom.TwoIso
      ((ringedSite X).localization (smallEtaleSite.mk p))
      ((ringedSite Y).localization (smallEtaleSite.mk q)) _ _
      (etaleRelocalizeConjugateScheme p g q)
      (Relocalization.parameterRingedHom p g f q hcomm))

-- The explicit parameter square and its mate under the specified Over adjunctions.
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.localSliceRestrictionMap
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.localSliceRestrictionMate
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.localSliceRestrictionMate_eq
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.localSliceRestrictionMate_app
-- Full comparisons at both parameters occur in these pasting identities.
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.affineSliceRestrictionMap_pasting
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.affineSliceRestrictionIso_pasting
#check @AlgebraicGeometry.AlgebraicSpace.EtaleReconstruction.affineSliceRestrictionMap_representable
