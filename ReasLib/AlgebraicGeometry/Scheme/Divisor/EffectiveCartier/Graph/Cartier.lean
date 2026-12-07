module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Graph
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf

/-! The Cartier divisor package attached to a relative section graph. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace EffectiveCartierGraph

variable {S : Scheme.{u}} {X T : Over S}

/-- The associated Picard class of a graph Cartier divisor. -/
noncomputable def graphPicardClass
    (p : T ⟶ X) (hp : IsEffectiveCartierDivisor (graph p)) :
    (pullback T.hom X.hom).PicardGroup :=
  let _ := hp
  WeilCohomology.effectiveCartierDivisorPicardClass (graph p) hp

theorem graphPicardClass_spec
    (p : T ⟶ X) (hp : IsEffectiveCartierDivisor (graph p)) :
    graphPicardClass p hp =
      WeilCohomology.effectiveCartierDivisorPicardClass (graph p)
        hp := rfl

end EffectiveCartierGraph

end AlgebraicGeometry
