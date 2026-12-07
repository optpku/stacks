module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Atlas

/-!
# Compatibility names for the large quotient stack

These names retain the chapter API for the canonical fppf stackification and atlas.
They use the same groupoid prestack and concrete stackification presentation as
`fppfQuotientStack`; no equivalence or additional choice is needed for this compatibility.
The small quotient realization remains owned by `SmallQuotient`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open Functor.IsFibered.InGroupoids.Stackification
open Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The projection of `[U/_p R]` is the co-Grothendieck projection of `G.points`. -/
theorem preQuotient_p {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (preQuotient G).p = groupoidPresheafProjection G.points := rfl

/-- The selected stackification presentation of `[U/_p R]` on `(Sch/S)_fppf`. -/
def stackificationPresentation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    Presentation (Scheme.fppfTopology.over S) (preQuotient G).p :=
  presentation (Scheme.fppfTopology.over S) (preQuotient G).p

/-- The comparison of `stackificationPresentation G` is a stackification of `[U/_p R]`. -/
theorem stackificationPresentation_spec {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (stackificationPresentation G).comparison :=
  (stackificationPresentation G).isStackification

/-- The quotient stack `[U/R]` associated to a groupoid in algebraic spaces, obtained by
stackifying `[U/_p R]` on `(Sch/S)_fppf`. -/
def quotientStack {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  (stackificationPresentation G).target

/-- The quotient stack is the target of the selected stackification of `[U/_p R]`. -/
theorem quotientStack_spec {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    quotientStack G = (stackificationPresentation G).target := rfl

/-- The quotient stack `[U/R]` is a stack in groupoids on the big fppf site of `S`. -/
instance instIsStackInGroupoids_quotientStack {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (quotientStack G).p :=
  StackOver.Groupoids.isStack (quotientStack G)

/-- The stackification comparison `1`-morphism `[U/_p R] ⟶ [U/R]`. -/
def stackificationHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    preQuotient G ⟶ (quotientStack G).toGroupoids :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (stackificationPresentation G).comparison.toBasedFunctor

/-- `stackificationHom` is a stackification of `[U/_p R]`. -/
theorem stackificationHom_isStackification {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    FiberedCategoryOver.Groupoids.Hom.IsStackification
      (Scheme.fppfTopology.over S) (stackificationHom G) :=
  (stackificationPresentation G).isStackification

/-- The canonical fppf atlas with the definitionally compatible legacy quotient-stack type. -/
def atlas {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (stackInSets G.U.left).p (quotientStack G).p :=
  fppfAtlas G

end AlgebraicGeometry.GroupoidAlgebraicSpace
