module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.FiberIsoClasses
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Size
public import ReasLib.CategoryTheory.Fibered.Stack.Equivalence

/-!
# The Picard stack of a morphism of algebraic spaces

The Picard projection is a stack in groupoids for the fppf topology, and its
fibers are essentially small.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The Picard projection of a morphism of algebraic spaces over `S` is a stack
in groupoids for the fppf topology on schemes over `S`. -/
instance isStackInGroupoids (f : X ⟶ B) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (p f) := sorry

/-- Every fiber of the Picard projection over a scheme over `S` is essentially
`u`-small. -/
instance fibers_essentiallySmall (f : X ⟶ B) (U : Over S) :
    ObjectProperty.EssentiallySmall.{u}
      (⊤ : ObjectProperty ((p f).Fiber U)) := sorry

/-- The Picard projection to schemes over the target is a stack in groupoids
for the relative fppf topology. -/
instance toSchemesOver_isStackInGroupoids (f : X ⟶ B) :
    IsStack.InGroupoids (SchemesOver.fppfTopology B) (toSchemesOver f) := sorry

/- Hom shrinking is conditional on genuine small Hom types. The
`ObjectProperty.EssentiallySmall` instance above does not supply this condition. -/

/-- The Picard projection with small Homs, on the same objects and base. -/
noncomputable abbrev smallHomProjection (f : X ⟶ B) [LocallySmall.{u} (Obj f)] :
    @CategoryTheory.Functor (ShrinkHoms (Obj f)) (inferInstance : Category.{u} _) (Over S) _ :=
  letI : LocallySmall.{u} (BasedCategory.ofFunctor (p f)).obj :=
    inferInstanceAs (LocallySmall.{u} (Obj f))
  GroupoidsOverOfSize.HomShrink.projection.{u + 1, u, u + 1, u + 1, u} (BasedCategory.ofFunctor (p f))

/-- Descent transports over the explicit Hom encoding/decoding comparison. -/
theorem smallHomProjection_isStack (f : X ⟶ B) [LocallySmall.{u} (Obj f)] :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (smallHomProjection f) :=
  letI : LocallySmall.{u} (BasedCategory.ofFunctor (p f)).obj :=
    inferInstanceAs (LocallySmall.{u} (Obj f))
  IsStack.InGroupoids.of_isEquivalence (Scheme.fppfTopology.over S)
    (GroupoidsOverOfSize.HomShrink.strictIso.{u + 1, u, u + 1, u + 1, u} (BasedCategory.ofFunctor (p f))).hom
    (GroupoidsOverOfSize.HomShrink.comparison.{u + 1, u, u + 1, u + 1, u} (BasedCategory.ofFunctor (p f))).isEquivalence
    (isStackInGroupoids f)

/-- A Picard input for the fixed-Hom FiniteHilbert API, provided the actual
Picard category is locally `u`-small. No unconditional resizing is asserted. -/
noncomputable def smallHomStack (f : X ⟶ B) [LocallySmall.{u} (Obj f)] :
    StackOver.Groupoids.{u + 1, u, u + 1, u} (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.ofProjectionWith (Scheme.fppfTopology.over S)
    (smallHomProjection f) (smallHomProjection_isStack f)

end AlgebraicGeometry.AlgebraicSpace.Picard

namespace AlgebraicGeometry.AlgebraicSpace

/-- The Picard stack of a morphism of algebraic spaces, as a stack in groupoids
for the fppf topology on schemes over the base scheme. -/
noncomputable def picardStack {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B) :
    StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.ofProjectionWith (Scheme.fppfTopology.over S) (Picard.p f)
    (Picard.isStackInGroupoids f)

end AlgebraicGeometry.AlgebraicSpace
