module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.Object

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open scoped AlgebraicGeometry

universe u v w

/- 60.8.1.1 -/
@[stacks 07I7]
#check (crystallineForgetful : ∀
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme),
    RelativeCRIS S I γ h_compatible X x₀ ⥤ Over X)

