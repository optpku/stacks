module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.UniversalMap
import StacksCheckRecall

/-!
# Definition 27.4.5 compatibility entry point

The relative spectrum is the existing glued scheme with its universal algebra map,
certified by proposition-valued representability and realization conditions.
Explicit candidate models and their data projections remain available separately.
-/

@[expose] public section

universe u

/- Definition 27.4.5: the glued model represents the relative-spectrum functor and
has the required affine-local realization. -/
@[stacks 01LW] #check
  (AlgebraicGeometry.Scheme.relativeSpectrumOver_isRelativeSpectrumOver :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} (A : S.QcAlgebraUnder),
      AlgebraicGeometry.Scheme.IsRelativeSpectrumOver
        (AlgebraicGeometry.Scheme.relativeSpectrumOver A))

/- The existing glued scheme, structural morphism, and universal family. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpectrumOver :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} (A : S.QcAlgebraUnder),
      AlgebraicGeometry.Scheme.RelativeSpectrumOver A)

/- The scheme projection of a candidate; certification is a separate condition. -/
#check (AlgebraicGeometry.Scheme.relativeSpec :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.{u})

/- The explicit data of a chosen relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.RelativeSpectrumOver :
    {S : AlgebraicGeometry.Scheme.{u}} → S.QcAlgebraUnder → Type (u + 1))

/- Construct a relative-spectrum model from its explicit scheme, structural morphism, and
universal family. -/
#check
  (AlgebraicGeometry.Scheme.RelativeSpectrumOver.ofPoint :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} (A : S.QcAlgebraUnder)
      {X : AlgebraicGeometry.Scheme.{u}} (π : X ⟶ S)
      (universalMap : (AlgebraicGeometry.Scheme.QcAlgebraUnder.forget S).obj A ⟶
        CategoryTheory.Under.mk
          (AlgebraicGeometry.RingedSpace.Hom.commRingSheafPushforwardMap π.toShHom)),
      AlgebraicGeometry.Scheme.RelativeSpectrumOver A)

/- The point of the relative-spectrum functor determined by an explicit model. -/
#check
  (AlgebraicGeometry.Scheme.RelativeSpectrumOver.point :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.relativeSpectrumPair A P.scheme)

/- The correctness predicate for an explicit relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.IsRelativeSpectrumOver :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder},
      AlgebraicGeometry.Scheme.RelativeSpectrumOver A → Prop)

/- The functor point determined by an explicit relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpecPoint :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.relativeSpectrumPair A
        (AlgebraicGeometry.Scheme.relativeSpec P))

/- The structural morphism of an explicit relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpecπ :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      P.scheme ⟶ S)

/- The universal family of an explicit relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpecUniversalFamily :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      (AlgebraicGeometry.Scheme.QcAlgebraUnder.forget S).obj A ⟶
        CategoryTheory.Under.mk
          (AlgebraicGeometry.RingedSpace.Hom.commRingSheafPushforwardMap P.π.toShHom))

/- The chosen point represents the relative-spectrum functor. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpecPoint_isRepresentedBy :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A)
      [AlgebraicGeometry.Scheme.IsRelativeSpectrumOver P],
      (AlgebraicGeometry.Scheme.relativeSpectrumFunctor A).IsRepresentedBy
        (AlgebraicGeometry.Scheme.relativeSpecPoint P))

/- The structural morphism realizes the relative spectrum. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpecπ_realizesRelativeSpectrum :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A)
      [AlgebraicGeometry.Scheme.IsRelativeSpectrumOver P],
      AlgebraicGeometry.Scheme.realizesRelativeSpectrum A
        (AlgebraicGeometry.Scheme.relativeSpecπ P))
