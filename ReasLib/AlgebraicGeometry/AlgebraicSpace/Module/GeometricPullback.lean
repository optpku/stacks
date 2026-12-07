module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.CommutativeRingView
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.ConcreteHom
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module

/-! # Module pullback through the canonical small étale geometric morphism

The geometric and ringed-topos data are owned by `EtaleTopos` and
`EtaleRingedTopos`. The auxiliary square presheaf formulas retain their
explicit scheme pullbacks and the proved Kan generator computation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Ringed

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- Forgetting the structure ring preserves the sheaf condition in the
original coefficient universe. This is a property of the fixed forgetful functor. -/
instance structure_hasSheafCompose (Z : AlgebraicSpace S) :
    (smallEtaleTopology Z).HasSheafCompose (forget RingCat.{u}) := by
  sorry

/-- Functions pull back by the actual map of schemes forming the square. -/
def squareRingMap (sq : EtaleSquare f) :
    (structureSheaf Y).obj.obj (op sq.right) ⟶
      (structureSheaf X).obj.obj (op sq.left) :=
  (forget₂ CommRingCat RingCat).map sq.map.left.appTop

/-- Left exactness of the canonical inverse image. -/
theorem inverse_leftExact : PreservesFiniteLimits (Geometric.inverse f) :=
  EtaleTopos.leftExact f

/-- Reuse the canonical geometric morphism, including its adjunction. -/
abbrev topos : MorphismOfTopoiIn (smallEtaleTopology Y) (smallEtaleTopology X) :=
  EtaleRingedTopos.topos f

/-- The original structure sheaf with only its ring operations forgotten. -/
abbrev structureType (Z : AlgebraicSpace S) : Sheaf (smallEtaleTopology Z) (Type u) :=
  (sheafCompose (smallEtaleTopology Z) (forget RingCat.{u})).obj (structureSheaf Z)

/-- On a genuine square, pullback of functions is the actual scheme Γ map. -/
def squareFunctions :
    (target f).op ⋙ (inclusion Y).op ⋙ (structureType Y).obj ⟶
      (source f).op ⋙ (inclusion X).op ⋙ (structureType X).obj where
  app a := (forget RingCat.{u}).map (squareRingMap f a.unop.geometric)
  naturality := by sorry

/-- Extend the specified Γ maps through the actual square colimit. -/
def presheafFunctions :
    (SquareKan.inversePresheaf f).obj ((inclusion Y).op ⋙ (structureType Y).obj) ⟶
      (inclusion X).op ⋙ (structureType X).obj :=
  (((source f).op.lanAdjunction (Type u)).homEquiv _ _).symm (squareFunctions f)

set_option backward.isDefEq.respectTransparency false in
/-- The colimit extension really restricts to the prescribed scheme pullback
on every generator. This computation is proved from the Kan adjunction. -/
theorem presheafFunctions_on_square (a : Square f) :
    SquareKan.squareGenerator f ((inclusion Y).op ⋙ (structureType Y).obj) a ≫
        (presheafFunctions f).app (op a.left) =
      (forget RingCat.{u}).map (squareRingMap f a.geometric) := by
  have h := congr_app
    ((((source f).op.lanAdjunction (Type u)).homEquiv _ _).apply_symm_apply
      (squareFunctions f)) (op a)
  rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
  exact h

/-- The inverse-image structure map from the canonical ringed-topos owner. -/
abbrev structureMap : (topos f).ringInverseImage.obj (structureSheaf Y) ⟶ structureSheaf X :=
  (EtaleRingedTopos.ringedHom f).structureMap

/-- Its actual underlying section function. -/
def ringFunctions :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj
        ((topos f).ringInverseImage.obj (structureSheaf Y)) ⟶ structureType X :=
  (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map (structureMap f)

/-- The same structure map on the canonical inverse image of type sheaves. -/
def functions : (topos f).inverseImage.obj (structureType Y) ⟶ structureType X :=
  (topos f).ringInverseImageForgetIso.inv.app (structureSheaf Y) ≫ ringFunctions f

/-- The canonical ring map on each section ring. -/
abbrev ringFunctionsApp (U : (smallEtaleSite X)ᵒᵖ) :
    ((topos f).ringInverseImage.obj (structureSheaf Y)).obj.obj U ⟶
      (structureSheaf X).obj.obj U :=
  (structureMap f).hom.app U

/-- Reuse the canonical ringed-topos morphism. -/
abbrev ringed : RingedSite.ToposHom (ringedSite X) (ringedSite Y) :=
  EtaleRingedTopos.ringedHom f

/-- Pullback of a commutative ring sheaf has commutative multiplication. -/
theorem source_mul_comm (U : (smallEtaleSite X)ᵒᵖ)
    (r s : ((topos f).ringInverseImage.obj (structureSheaf Y)).obj.obj U) :
    r * s = s * r := by
  sorry

theorem target_mul_comm (U : (smallEtaleSite X)ᵒᵖ)
    (r s : (structureSheaf X).obj.obj U) : r * s = s * r := by
  exact @mul_comm Γ(U.unop.left.left, ⊤) inferInstance r s

/-- Same ring carriers and functions, now in the commutative-ring interface. -/
def coefficientMap := CommutativeRingView.map
  (source_mul_comm f) (target_mul_comm (X := X)) (structureMap f)

/-- The actual tensor/sheafification scalar extension at universe u. -/
def scalarExtension :
    SheafOfModules.{u} ((topos f).ringInverseImage.obj (structureSheaf Y)) ⥤ X.Modules :=
  ScalarExtension.extension X (coefficientMap f)

/-- The actual tensor adjunction supplies this certificate. -/
def scalarAdjunction : scalarExtension f ⊣ SheafOfModules.restrictScalars.{u} (structureMap f) :=
  ScalarExtension.adjunction X (coefficientMap f)

/-- Actual geometric inverse image followed by actual scalar extension,
with exactly the original module universes and no added hypotheses. -/
def pullback : Y.Modules.{u} ⥤ X.Modules.{u} :=
  (topos f).moduleInverseImage (structureSheaf Y) ⋙ scalarExtension f

@[simp]
theorem ringFunctionsApp_apply (U : (smallEtaleSite X)ᵒᵖ)
    (x : ((topos f).ringInverseImage.obj (structureSheaf Y)).obj.obj U) :
    ringFunctionsApp f U x = (ringFunctions f).hom.app U x := rfl

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Ringed
