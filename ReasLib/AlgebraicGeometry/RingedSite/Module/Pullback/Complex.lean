module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of complexes of modules on ringed sites

The inverse-image functor of a bundled morphism of ringed sites acts degreewise on homological
complexes.  This is pure functorial data: it is independent of flatness, K-flatness, and any
commutative presentation of the structure sheaves.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

namespace RingedSite.Hom

/-- Module pullback applied degreewise to unbounded cochain complexes. -/
@[stacks 0G7E "complex pullback"]
noncomputable abbrev modulePullbackComplex.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint] :
    CochainComplex (ModuleCat.{z} Y) ℤ ⥤ CochainComplex (ModuleCat.{z} X) ℤ :=
  (f.modulePullback.{z}).mapHomologicalComplex (up ℤ)

/-- Module pullback on the homotopy category of unbounded cochain complexes. -/
@[stacks 0G7E "homotopy-category pullback"]
noncomputable abbrev modulePullbackHomotopy.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint] :
    HomotopyCategory (ModuleCat.{z} Y) (up ℤ) ⥤
      HomotopyCategory (ModuleCat.{z} X) (up ℤ) :=
  (f.modulePullback.{z}).mapHomotopyCategory (up ℤ)

namespace modulePullbackComplex

/-- In each degree, complex pullback is the underlying module pullback. -/
@[simp]
theorem obj_X.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    (K : CochainComplex (ModuleCat.{z} Y) ℤ) (n : ℤ) :
    ((f.modulePullbackComplex.{z}).obj K).X n = f.modulePullback.{z}.obj (K.X n) := rfl

/-- Complex pullback applies module pullback to the actual differential. -/
@[simp]
theorem obj_d.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    (K : CochainComplex (ModuleCat.{z} Y) ℤ) (i j : ℤ) :
    ((f.modulePullbackComplex.{z}).obj K).d i j =
      f.modulePullback.{z}.map (K.d i j) := rfl

/-- The component of a pulled-back chain map is module pullback of its component. -/
@[simp]
theorem map_f.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    {K L : CochainComplex (ModuleCat.{z} Y) ℤ} (φ : K ⟶ L) (n : ℤ) :
    ((f.modulePullbackComplex.{z}).map φ).f n =
      f.modulePullback.{z}.map (φ.f n) := rfl

end modulePullbackComplex

namespace modulePullbackHomotopy

/-- The representative complex of homotopy-category pullback is degreewise module pullback of
the representative complex. -/
@[stacks 0G7E "homotopy representative", simp]
theorem obj_as.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    (K : HomotopyCategory (ModuleCat.{z} Y) (up ℤ)) :
    ((f.modulePullbackHomotopy.{z}).obj K).as =
      (f.modulePullbackComplex.{z}).obj K.as := rfl

/-- On a represented chain map, homotopy pullback is the quotient of the degreewise
pullback.  Descent is Mathlib's proved transport of homotopies, not a selected lift. -/
@[simp]
theorem map_quotient.{z, uX, vX, uY, vY, w}
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    {K L : CochainComplex (ModuleCat.{z} Y) ℤ} (φ : K ⟶ L) :
    (f.modulePullbackHomotopy.{z}).map
        ((HomotopyCategory.quotient (ModuleCat.{z} Y) (up ℤ)).map φ) =
      (HomotopyCategory.quotient (ModuleCat.{z} X) (up ℤ)).map
        ((f.modulePullbackComplex.{z}).map φ) := rfl

end modulePullbackHomotopy
end RingedSite.Hom
