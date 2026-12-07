module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Ringed
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace.Cotangent
universe u
/- 92.27.1.1 -/
#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.structureSheaf :
  ∀ (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ)),
    Sheaf (AlgebraicGeometry.AlgebraicSpace.Cotangent.topology Λ X) CommRingCat.{u + 1})
#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.π :
  ∀ (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ)),
    RingedSite.ToposHom
      (AlgebraicGeometry.AlgebraicSpace.Cotangent.underlineRingedSite Λ X)
      (AlgebraicGeometry.AlgebraicSpace.commRingedSiteLift X))
