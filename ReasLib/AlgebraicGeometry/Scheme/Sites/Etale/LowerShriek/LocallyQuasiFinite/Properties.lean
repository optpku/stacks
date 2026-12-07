module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk

/-!
# Stalk formula, exactness, and coproducts for compact-support direct image

For a locally quasi-finite morphism `f : X ⟶ Y`, the functor
`f_!` on abelian étale sheaves has stalks `(f_! F)_ȳ ≅ ⊕_{f(x̄)=ȳ} F_x̄`,
and is exact and commutes with direct sums.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The Grothendieck structure on abelian étale sheaves is transported from
mathlib's essentially small affine étale site. -/
theorem smallEtaleAbelianSheaf_isGrothendieckAbelian (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := by
  exact isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}

/-- Morphisms of abelian étale sheaves are small in the coefficient universe. -/
theorem smallEtaleAbelianSheaf_locallySmall (X : Scheme.{u}) :
    LocallySmall.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (smallEtaleAbelianSheaf_isGrothendieckAbelian X).locallySmall

attribute [local instance] smallEtaleAbelianSheaf_locallySmall

/-- Abelian sheaves on the small étale site have all small colimits. -/
theorem smallEtaleAbelianSheaf_hasColimits (X : Scheme.{u}) :
    HasColimitsOfSize.{u, u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := by
  letI := smallEtaleAbelianSheaf_isGrothendieckAbelian X
  exact IsGrothendieckAbelian.hasColimits (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- Abelian sheaves on the small étale site admit a separator. The size bound
comes from the essentially small affine étale site. -/
theorem smallEtaleAbelianSheaf_hasSeparator (X : Scheme.{u}) :
    HasSeparator (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (smallEtaleAbelianSheaf_isGrothendieckAbelian X).hasSeparator

/-- The category of abelian étale sheaves is well-copowered, since it is a
well-powered abelian category. -/
theorem smallEtaleAbelianSheaf_wellCopowered (X : Scheme.{u}) :
    WellPowered.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})ᵒᵖ := by
  letI := smallEtaleAbelianSheaf_isGrothendieckAbelian X
  letI : LocallySmall.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    (smallEtaleAbelianSheaf_isGrothendieckAbelian X).locallySmall
  letI : WellPowered.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.wellPowered (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
  exact Abelian.wellPowered_opposite

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
  [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- Compact-support direct image along a locally quasi-finite morphism has
stalks naturally isomorphic to the coproduct of the abelian étale stalks at
same-field geometric lifts. -/
@[stacks 0F5F]
def lowerShriekStalkIso (ybar : GeometricPoint Y) :
    lowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber ≅
      abelianStalkCoproduct f ybar :=
  Functor.isoWhiskerLeft (lowerShriekPresheaf f)
      ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}) ≪≫
    lowerShriekPresheafStalkIso f ybar

/-- The identification of `lowerShriekStalkIso` at an abelian étale sheaf `F`. -/
def lowerShriekStalkIso_app (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriek f).obj F) ≅
      (abelianStalkCoproduct f ybar).obj F :=
  (lowerShriekStalkIso f ybar).app F

/-- Compact-support direct image of abelian étale sheaves along a locally
quasi-finite morphism is exact. -/
@[stacks 0F5F]
theorem lowerShriek_exact :
    exactFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (lowerShriek f) :=
  sorry

end

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- Compact-support direct image along a locally quasi-finite morphism preserves
finite limits. -/
instance lowerShriek_preservesFiniteLimits [LocallyOfFiniteType f] :
    PreservesFiniteLimits (lowerShriek f) :=
  sorry

/-- Compact-support direct image along a locally quasi-finite morphism preserves
finite colimits. -/
instance lowerShriek_preservesFiniteColimits [LocallyOfFiniteType f] :
    PreservesFiniteColimits (lowerShriek f) :=
  sorry

/-- Compact-support direct image of abelian étale sheaves along a locally
quasi-finite morphism preserves arbitrary coproducts. -/
@[stacks 0F5F, instance]
instance lowerShriek_preservesCoproducts [LocallyOfFiniteType f] {I : Type u} :
    PreservesColimitsOfShape (Discrete I) (lowerShriek f) :=
  sorry

/-- Compact-support direct image preserves all small colimits: it preserves
coequalizers and coproducts by the preceding properties. -/
instance lowerShriek_preservesColimits [LocallyOfFiniteType f] :
    PreservesColimitsOfSize.{u, u} (lowerShriek f) := by
  letI : HasCoproducts.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    fun I => (smallEtaleAbelianSheaf_hasColimits X).has_colimits_of_shape (Discrete I)
  exact preservesColimits_of_preservesCoequalizers_and_coproducts (lowerShriek f)

end AlgebraicGeometry.Scheme.Etale

end
