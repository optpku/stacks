module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.CategoryTheory.Sites.SheafGroupoid.Quotient
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification

/-!
# The canonical fppf quotient stack of an algebraic-space groupoid

The quotient stack is the stackification of the co-Grothendieck projection of the
groupoid-valued functor of scheme points on the fppf site over the base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open CategoryTheory.CategoryOfElements Opposite
open Functor.IsFibered.InGroupoids.Stackification
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- Composition in the sheaf groupoid uses the opposite ordering of the two
pullback projections: its first arrow is the earlier arrow. -/
def sheafGroupoidComposition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    pullback ((Over.post smallSheafFunctor).map G.t)
      ((Over.post smallSheafFunctor).map G.s) ⟶
        (Over.post smallSheafFunctor).obj G.R :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _)
      (pullback.condition.symm) ≫
    (PreservesPullback.iso (Over.post smallSheafFunctor) G.s G.t).inv ≫
      (Over.post smallSheafFunctor).map G.c

/-- Forgetting representability preserves all the internal groupoid equations,
with composition ordered as earlier arrow followed by later arrow. -/
theorem sheafGroupoid_laws {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    SheafGroupoid.Laws ((Over.post smallSheafFunctor).map G.s)
      ((Over.post smallSheafFunctor).map G.t)
      ((Over.post smallSheafFunctor).map G.e)
      ((Over.post smallSheafFunctor).map G.i) (sheafGroupoidComposition G) := sorry

/-- An algebraic-space groupoid, viewed in the canonical internal-sheaf-groupoid
owner. Its object and arrow sheaves are the original small sheaves of points;
the only change of convention is the order of composable arrows. -/
def toSheafGroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    SheafGroupoid (Scheme.fppfTopology.over S) (toSmallSheaf B) where
  U := (Over.post smallSheafFunctor).obj G.U
  R := (Over.post smallSheafFunctor).obj G.R
  s := (Over.post smallSheafFunctor).map G.s
  t := (Over.post smallSheafFunctor).map G.t
  e := (Over.post smallSheafFunctor).map G.e
  i := (Over.post smallSheafFunctor).map G.i
  c := sheafGroupoidComposition G
  laws := sheafGroupoid_laws G

/-- Forgetting representability retains the object sheaf. -/
theorem toSheafGroupoid_U {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toSheafGroupoid.U.left = toSmallSheaf G.U.left := rfl

/-- Forgetting representability retains the arrow sheaf. -/
theorem toSheafGroupoid_R {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toSheafGroupoid.R.left = toSmallSheaf G.R.left := rfl

/-- The selected stackification presentation of `[U/_p R]` on `(Sch/S)_fppf`. -/
def fppfQuotientStackPresentation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    Presentation (Scheme.fppfTopology.over S) (groupoidPresheafProjection G.points) :=
  presentation (Scheme.fppfTopology.over S) (groupoidPresheafProjection G.points)

/-- The quotient stack `[U/R]` of a groupoid in algebraic spaces over `B`, as the selected
stackification of `[U/_p R]` on `(Sch/S)_fppf`.

This is the large-Hom facade of the canonical stackification presentation.  The
generic internal-sheaf owner is `SheafGroupoid.quotientStack`; the two
universe realizations are connected by the explicit comparison data in
`SmallQuotient` and do not define separate quotient mathematics. -/
abbrev fppfQuotientStack {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  (fppfQuotientStackPresentation G).target

end AlgebraicGeometry.GroupoidAlgebraicSpace
