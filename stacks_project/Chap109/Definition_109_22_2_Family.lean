module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stable

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Stable fibres and stable morphisms of schemes. -/
#check (AlgebraicGeometry.SchemeOverField.IsStableFibre :
  ∀ {k : Type u} [Field k], SchemeOverField k → Prop)

#check (AlgebraicGeometry.IsStableFamily :
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop)
