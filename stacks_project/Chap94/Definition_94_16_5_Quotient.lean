module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification
public import stacks_project.Chap78.Definition_78_11_1_Groupoid
public import stacks_project.Chap94.Definition_94_12_1_Representable

/-!
# Quotient stacks of groupoids in algebraic spaces

The small quotient and atlas constructions are owned by `SmallQuotient`. This facade
checks their source-facing types without introducing parallel declarations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace
open scoped Bicategory Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/- The prestack `[U /ₚ R]` associated to a groupoid in algebraic spaces, obtained as the
co-Grothendieck construction of `groupoidPresheaf`. -/
#check (SmallQuotient.preQuotient :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B),
    GroupoidsOver S)

/- The projection of `[U /ₚ R]` is the co-Grothendieck projection of `groupoidPresheaf`. -/
#check (SmallQuotient.preQuotient_p :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    (SmallQuotient.preQuotient G).p =
      Pseudofunctor.CoGrothendieck.groupoidPresheafProjection G.groupoidPresheaf)

/- The selected stackification presentation of `[U /ₚ R]`. -/
#check (SmallQuotient.stackificationPresentation :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    AlgebraicGeometry.GroupoidsOver.Stackification.Presentation (SmallQuotient.preQuotient G).p)

/- The comparison of `stackificationPresentation G` is a stackification of `[U /ₚ R]`. -/
#check (SmallQuotient.stackificationPresentation_spec :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (SmallQuotient.stackificationPresentation G).comparison)

/- The quotient stack `[U / R]` associated to a groupoid in algebraic spaces, obtained by
stackifying `[U /ₚ R]`. -/
#check (SmallQuotient.quotientStack :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B),
    GroupoidsOver S)

/- The quotient stack is the target of the selected stackification of `[U /ₚ R]`. -/
#check (SmallQuotient.quotientStack_spec :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    (SmallQuotient.quotientStack G) = (SmallQuotient.stackificationPresentation G).target.toGroupoids)

/- The stackification comparison `1`-morphism `[U /ₚ R] ⟶ [U / R]`. -/
#check (SmallQuotient.stackificationHom :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    (SmallQuotient.preQuotient G) ⟶ (SmallQuotient.quotientStack G))

/- `stackificationHom` is a stackification of `[U /ₚ R]`. -/
#check (SmallQuotient.stackificationHom_isStackification :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    FiberedCategoryOver.Groupoids.Hom.IsStackification
      (Scheme.fppfTopology.over S) (SmallQuotient.stackificationHom G))

/- The functor on total categories sending a `T`-valued point of `U` to the corresponding
object of `[U /ₚ R]`. -/
#check (SmallQuotient.atlasToPreQuotientFunctor :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    G.U.left.toGroupoids.total ⥤ (SmallQuotient.preQuotient G).total)

/- The base of `atlasToPreQuotientFunctor G x` is the scheme underlying the point `x`. -/
#check (SmallQuotient.atlasToPreQuotientFunctor_base :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : G.U.left.toGroupoids.total),
    ((SmallQuotient.atlasToPreQuotientFunctor G).obj x).base = x.unop.fst.unop)

/- The canonical `1`-morphism `𝒮_U ⟶ [U /ₚ R]` sending objects of `U` to objects of the
prestack. -/
#check (SmallQuotient.atlasToPreQuotient :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B),
    G.U.left.toGroupoids ⟶ (SmallQuotient.preQuotient G))

/- The atlas `1`-morphism `𝒮_U ⟶ [U / R]`. -/
#check (SmallQuotient.atlas :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B),
    G.U.left.toGroupoids ⟶ (SmallQuotient.quotientStack G))

/- The atlas factors as the object inclusion into `[U /ₚ R]` followed by stackification. -/
#check (SmallQuotient.atlas_eq :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B),
    (SmallQuotient.atlas G) = (SmallQuotient.atlasToPreQuotient G) ≫ (SmallQuotient.stackificationHom G))

end AlgebraicGeometry.GroupoidAlgebraicSpace
