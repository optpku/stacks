module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction

/-!
# Étale comparison for relative differentials of algebraic spaces

The canonical pullback comparison of relative differentials is invertible when
both the source and base morphisms in the square are étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}}

/-- The restricted universal derivation vanishes on the inverse image of the new base:
étale localization of the base introduces no relative differentials. -/
theorem restrictedUniversalDerivation_base {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB]
    (U : (smallEtaleSite X2)ᵒᵖ)
    (a : (commInverseImageStructureSheaf sX2).obj.obj U) :
    (universalDerivation sX1).d
        (X := (Modules.restrictPostcompose f).op.obj U)
        ((commInverseImageStructureSheafMap sX2).hom.app U a) = 0 := sorry

/-- Restrict the actual universal differential section by section along an étale map. -/
def restrictedUniversalDerivation {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    derivations sX2 (Modules.restrict (relativeDifferentials sX1) f) where
  d {X} := (universalDerivation sX1).d
    (X := (Modules.restrictPostcompose f).op.obj X)
  d_mul {X} a b := (universalDerivation sX1).d_mul
    (X := (Modules.restrictPostcompose f).op.obj X) a b
  d_map {X Y} ρ a := (universalDerivation sX1).d_map
    (X := (Modules.restrictPostcompose f).op.obj X)
    (Y := (Modules.restrictPostcompose f).op.obj Y)
    ((Modules.restrictPostcompose f).op.map ρ) a
  d_app a := restrictedUniversalDerivation_base sB f sX1 sX2 sq _ a

/-- The inverse étale comparison descends the restricted universal derivation and then
uses the canonical identification of étale restriction with module pullback. -/
def comparisonInvOfEtale {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    relativeDifferentials sX2 ⟶ (Modules.pullback f).obj (relativeDifferentials sX1) :=
  SheafOfModules.RingedSite.relativeDifferentialDesc
      (commInverseImageStructureSheafMap sX2)
      (restrictedUniversalDerivation sB f sX1 sX2 sq) ≫
    (Modules.restrictIsoPullback (relativeDifferentials sX1) f).hom

/-- The canonical comparison and the descended restricted differential are mutual inverses. -/
theorem comparisonInvOfEtale_inverse_laws {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    (comparison f sB sX1 sX2 sq ≫ comparisonInvOfEtale sB f sX1 sX2 sq = 𝟙 _) ∧
      (comparisonInvOfEtale sB f sX1 sX2 sq ≫ comparison f sB sX1 sX2 sq = 𝟙 _) :=
  sorry

/-- The étale differential comparison with both maps specified by universal derivations. -/
def comparisonIsoOfEtale {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    (Modules.pullback f).obj (relativeDifferentials sX1) ≅ relativeDifferentials sX2 where
  hom := comparison f sB sX1 sX2 sq
  inv := comparisonInvOfEtale sB f sX1 sX2 sq
  hom_inv_id := (comparisonInvOfEtale_inverse_laws sB f sX1 sX2 sq).1
  inv_hom_id := (comparisonInvOfEtale_inverse_laws sB f sX1 sX2 sq).2

/-- The inverse projection retains the descended restricted universal differential. -/
theorem comparisonIsoOfEtale_inv {B1 B2 X1 X2 : AlgebraicSpace S}
    (sB : B2 ⟶ B1) (f : X2 ⟶ X1) (sX1 : X1 ⟶ B1) (sX2 : X2 ⟶ B2)
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    (comparisonIsoOfEtale sB f sX1 sX2 sq).inv =
      comparisonInvOfEtale sB f sX1 sX2 sq := rfl

/-- For a commutative square of algebraic spaces whose horizontal morphisms are étale,
the canonical pullback comparison on relative differentials is an isomorphism. -/
instance comparison_isIso_of_etale {B1 B2 X1 X2 : AlgebraicSpace S}
    {sB : B2 ⟶ B1} {f : X2 ⟶ X1} {sX1 : X1 ⟶ B1} {sX2 : X2 ⟶ B2}
    (sq : f ≫ sX1 = sX2 ≫ sB) [Etale f] [Etale sB] :
    IsIso (comparison f sB sX1 sX2 sq) :=
  (comparisonIsoOfEtale sB f sX1 sX2 sq).isIso_hom

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials
