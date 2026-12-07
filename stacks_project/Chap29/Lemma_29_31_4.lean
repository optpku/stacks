module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.AffineBaseChange
import StacksCheckRecall

open CategoryTheory Limits

universe u

variable {Z X Z' X' : AlgebraicGeometry.Scheme.{u}}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
variable [AlgebraicGeometry.IsImmersion i] [AlgebraicGeometry.IsImmersion i']
variable (sq : IsPullback f i i' g)

/- Lemma 29.31.4: for a cartesian square of scheme immersions, the canonical conormal comparison
is an epimorphism; it is an isomorphism when the ambient morphism is flat. -/
@[stacks 0473] #check
  (AlgebraicGeometry.Scheme.Hom.Conormal.map_epi_of_isPullback sq :
    Epi (AlgebraicGeometry.Scheme.Hom.Conormal.map sq.toCommSq))

variable [AlgebraicGeometry.Flat g]

/- Under flat base change, the same canonical conormal comparison is an isomorphism. -/
#check
  (AlgebraicGeometry.Scheme.Hom.Conormal.map_isIso_of_isPullback_of_flat sq :
    IsIso (AlgebraicGeometry.Scheme.Hom.Conormal.map sq.toCommSq))

/- The affine chart identifies the actual scheme conormal arrow with the ideal cotangent
base-change map after transporting both ends through the canonical affine section maps. -/
section AffineChart

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]
variable (I : Ideal S)

#check
  (AlgebraicGeometry.Scheme.Hom.Conormal.affineBaseChangeTransportedMap_eq_tensorCotangentHom
    I :
      AlgebraicGeometry.Scheme.Hom.Conormal.affineBaseChangeTransportedMap I =
        Ideal.tensorCotangentHom R T I)

end AffineChart
