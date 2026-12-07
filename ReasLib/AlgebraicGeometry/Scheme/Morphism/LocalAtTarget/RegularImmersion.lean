module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Target locality of regular immersions

This file records target locality of Koszul-regular, `H₁`-regular, and quasi-regular
immersions for morphisms of schemes. The locality statement uses the fppf precoverage;
the corresponding fpqc statement is false without an additional finiteness hypothesis.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsKoszulRegularImmersion

/- Koszul-regular immersions are local on the target for the fppf precoverage. -/
instance isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsKoszulRegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage := sorry

end AlgebraicGeometry.IsKoszulRegularImmersion

namespace AlgebraicGeometry.IsH1RegularImmersion

/- `H₁`-regular immersions are local on the target for the fppf precoverage. -/
instance isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsH1RegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage := sorry

end AlgebraicGeometry.IsH1RegularImmersion

namespace AlgebraicGeometry.IsQuasiRegularImmersion

/- Quasi-regular immersions are local on the target for the fppf precoverage. -/
instance isLocalAtTargetFppf :
    MorphismProperty.IsLocalAtTarget
      ((fun _ _ f ↦ AlgebraicGeometry.IsQuasiRegularImmersion f) :
        MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage := sorry

end AlgebraicGeometry.IsQuasiRegularImmersion
