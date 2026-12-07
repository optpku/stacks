module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.AffineRealization
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace.Cotangent
universe u
/- 92.27.1.1 -/
#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.affineScheme :
  ∀ (Λ : CommRingCat.{u}) (X : AlgebraicGeometry.AlgebraicSpace (Spec Λ)),
    AlgebraicGeometry.AlgebraicSpace.Cotangent.category Λ X ⥤ Scheme.{u})
