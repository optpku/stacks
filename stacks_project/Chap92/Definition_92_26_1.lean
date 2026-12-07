module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.SiteTransport
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent

universe u

/- Definition 92.26.1: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic
spaces over `S`. The cotangent complex `L_{X/Y}` of `X` over `Y` is the cotangent
complex of the morphism of ringed topoi `f_small` between the small étale sites of
`X` and `Y` (see Properties of Spaces, Lemma 66.21.3 and Definition 92.22.1). -/
@[stacks 08VD]
#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.cotangentCochain :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y),
    CochainComplex (AlgebraicGeometry.AlgebraicSpace.Cotangent.CommModules X) ℤ)

#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.cotangent :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y),
    DerivedCategory (AlgebraicGeometry.AlgebraicSpace.Cotangent.CommModules X))
#check (AlgebraicGeometry.AlgebraicSpace.Cotangent.cotangentCochain_eq :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y),
    AlgebraicGeometry.AlgebraicSpace.Cotangent.cotangentCochain f =
      AlgebraicGeometry.AlgebraicSpace.Cotangent.cotangentCochainObj
        (AlgebraicGeometry.AlgebraicSpace.Cotangent.structureMapLift f))

-- Both endpoints and both transports are checked explicitly: the source is the cotangent
-- complex of the actual small étale ringed-topos morphism, not just a structure-map alias.
#check (SiteTransport.nativeCochainIso :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S) {Y : AlgebraicSpace S} (f : X ⟶ Y),
    ((SheafOfModules.restrictScalars.{u + 1}
      (SheafOfModules.RingedSite.ringSheafMap.{u + 1, u + 1, u + 1} (SiteTransport.nativeCoefficientIso X).hom)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((SheafOfModules.RingedSite.CotangentComplex.UniverseLift.moduleLift.{u, u + 1}
        (smallEtaleTopology X) (commStructureSheaf X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((ringedToposHom f).commRingCotangentComplex.{u + 1, u + 1, u, u, u}
            (JC := smallEtaleTopology X) (JD := smallEtaleTopology Y)
          (OC := commStructureSheaf X) (OD := commStructureSheaf Y)))) ≅
      ((SiteTransport.moduleEquivalence X (commStructureSheafLift X)).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cotangentCochain f))

#check (SiteTransport.nativeDerivedIso :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S) {Y : AlgebraicSpace S} (f : X ⟶ Y),
    DerivedCategory.Q.obj
      (((SheafOfModules.restrictScalars.{u + 1}
        (SheafOfModules.RingedSite.ringSheafMap.{u + 1, u + 1, u + 1} (SiteTransport.nativeCoefficientIso X).hom)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((SheafOfModules.RingedSite.CotangentComplex.UniverseLift.moduleLift.{u, u + 1}
          (smallEtaleTopology X) (commStructureSheaf X)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (((ringedToposHom f).commRingCotangentComplex.{u + 1, u + 1, u, u, u}
            (JC := smallEtaleTopology X) (JD := smallEtaleTopology Y)
          (OC := commStructureSheaf X) (OD := commStructureSheaf Y))))) ≅
      DerivedCategory.Q.obj
        (((SiteTransport.moduleEquivalence X (commStructureSheafLift X)).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cotangentCochain f)))
