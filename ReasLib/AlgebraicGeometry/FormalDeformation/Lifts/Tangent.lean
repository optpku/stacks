module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Dimension.Free
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Localization
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Types
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor

/-!
# Square-zero lifts and tangent tensors

Lifts of a residue-fibre object along a square-zero extension identify with the
isomorphism classes of its residue slice. Under Schlessinger's second condition,
finite-basis coordinates identify these classes with the tangent tensor product.
-/

@[expose] public section

open scoped Module.CommOpposite

noncomputable section

set_option backward.privateInPublic true

open CategoryTheory
open ArtinianLocalAlgCat
open scoped TensorProduct

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

variable (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op]
variable (x0 : p.Fiber (residue Λ k)) (V : FGModuleCat.{u} k)

/-- The underlying over-object of a square-zero lift lies over the square-zero algebra. -/
theorem objectLift_obj_squareZero
    (a : ObjectLift p (squareZeroToResidue Λ k V) x0) :
    (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).obj a.val =
      squareZero Λ k V := by
  exact @IsHomLift.domain_eq _ _ _ _ p _ _ _ _
    (squareZeroToResidue Λ k V) a.val.hom a.property

/-- A square-zero residue-slice fibre object lies over the augmentation to the residue field. -/
theorem isHomLift_squareZero_of_overFiber
    (y : (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber (squareZero Λ k V)) :
    p.IsHomLift (squareZeroToResidue Λ k V) y.val.hom := by
  have residueHom_eq {A : ArtinianLocalAlgCat Λ k} (f g : A ⟶ residue Λ k) : f = g := by
    apply Hom.ext
    apply AlgHom.ext
    intro a
    have hf := congrArg
      (fun h : IsLocalRing.ResidueField A.carrier →ₐ[Λ] k ↦
        h (IsLocalRing.residue A.carrier a)) f.residue_compat
    have hg := congrArg
      (fun h : IsLocalRing.ResidueField A.carrier →ₐ[Λ] k ↦
        h (IsLocalRing.residue A.carrier a)) g.residue_compat
    change (residue Λ k).residueFieldIso (IsLocalRing.residue k (f.hom a)) = _ at hf
    change (residue Λ k).residueFieldIso (IsLocalRing.residue k (g.hom a)) = _ at hg
    exact (IsLocalRing.residue k).injective
      ((residue Λ k).residueFieldIso.injective (hf.trans hg.symm))
  exact IsHomLift.of_commsq p _ _ y.property x0.property (residueHom_eq _ _)

/-- Repackaging a lift in the residue-slice fibre and back recovers the lift. -/
private theorem objectLiftSquareZeroEquivFiber_left_inv :
    Function.LeftInverse
      (fun y : (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber
          (squareZero Λ k V) ↦
        (⟨y.val, isHomLift_squareZero_of_overFiber p x0 V y⟩ :
          ObjectLift p (squareZeroToResidue Λ k V) x0))
      (fun a : ObjectLift p (squareZeroToResidue Λ k V) x0 ↦
        ⟨a.val, objectLift_obj_squareZero p x0 V a⟩) := by
  intro a
  apply Subtype.ext
  rfl

/-- Repackaging a residue-slice fibre object as a lift and back recovers the object. -/
private theorem objectLiftSquareZeroEquivFiber_right_inv :
    Function.RightInverse
      (fun y : (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber
          (squareZero Λ k V) ↦
        (⟨y.val, isHomLift_squareZero_of_overFiber p x0 V y⟩ :
          ObjectLift p (squareZeroToResidue Λ k V) x0))
      (fun a : ObjectLift p (squareZeroToResidue Λ k V) x0 ↦
        ⟨a.val, objectLift_obj_squareZero p x0 V a⟩) := by
  intro a
  apply Subtype.ext
  rfl

/-- Square-zero lifts correspond to objects of the square-zero fibre of the residue slice. -/
def objectLiftSquareZeroEquivFiber :
    ObjectLift p (squareZeroToResidue Λ k V) x0 ≃
      (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber (squareZero Λ k V) where
  toFun a := ⟨a.val, objectLift_obj_squareZero p x0 V a⟩
  invFun y := ⟨y.val, isHomLift_squareZero_of_overFiber p x0 V y⟩
  left_inv := objectLiftSquareZeroEquivFiber_left_inv p x0 V
  right_inv := objectLiftSquareZeroEquivFiber_right_inv p x0 V

/-- The object comparison preserves the underlying over-object of a lift. -/
theorem objectLiftSquareZeroEquivFiber_apply
    (a : ObjectLift p (squareZeroToResidue Λ k V) x0) :
    objectLiftSquareZeroEquivFiber p x0 V a =
      ⟨a.val, objectLift_obj_squareZero p x0 V a⟩ := rfl

/-- The inverse object comparison preserves the underlying over-object of a fibre object. -/
theorem objectLiftSquareZeroEquivFiber_symm_apply
    (y : (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber (squareZero Λ k V)) :
    (objectLiftSquareZeroEquivFiber p x0 V).symm y =
      ⟨y.val, isHomLift_squareZero_of_overFiber p x0 V y⟩ := rfl

/-- Isomorphic lifts give isomorphic objects in the residue-slice fibre. -/
theorem objectLiftSquareZeroEquivFiber_preserves_iso
    (a b : ObjectLift p (squareZeroToResidue Λ k V) x0) (h : IsIsomorphic a b) :
    IsIsomorphic (objectLiftSquareZeroEquivFiber p x0 V a)
      (objectLiftSquareZeroEquivFiber p x0 V b) := sorry

/-- Isomorphic residue-slice fibre objects give isomorphic lifts. -/
theorem objectLiftSquareZeroEquivFiber_symm_preserves_iso
    (y z : (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p).Fiber (squareZero Λ k V))
    (h : IsIsomorphic y z) :
    IsIsomorphic ((objectLiftSquareZeroEquivFiber p x0 V).symm y)
      ((objectLiftSquareZeroEquivFiber p x0 V).symm z) := sorry

/-- The quotient comparison followed by its inverse recovers each lift class. -/
private theorem liftsSquareZeroEquivIsoClass_left_inv :
    Function.LeftInverse
      (Quotient.map (objectLiftSquareZeroEquivFiber p x0 V).symm
        (fun {left right} isomorphism ↦
          objectLiftSquareZeroEquivFiber_symm_preserves_iso p x0 V left right isomorphism) :
        (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
          (squareZero Λ k V) → lifts p (squareZeroToResidue Λ k V) x0)
      (Quotient.map (objectLiftSquareZeroEquivFiber p x0 V)
        (fun {left right} isomorphism ↦
          objectLiftSquareZeroEquivFiber_preserves_iso p x0 V left right isomorphism)) := by
  intro value
  induction value using Quotient.inductionOn with
  | h a =>
    exact congrArg Quotient.mk'' ((objectLiftSquareZeroEquivFiber p x0 V).left_inv a)

/-- The inverse quotient comparison followed by the comparison recovers each fibre class. -/
private theorem liftsSquareZeroEquivIsoClass_right_inv :
    Function.RightInverse
      (Quotient.map (objectLiftSquareZeroEquivFiber p x0 V).symm
        (fun {left right} isomorphism ↦
          objectLiftSquareZeroEquivFiber_symm_preserves_iso p x0 V left right isomorphism) :
        (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
          (squareZero Λ k V) → lifts p (squareZeroToResidue Λ k V) x0)
      (Quotient.map (objectLiftSquareZeroEquivFiber p x0 V)
        (fun {left right} isomorphism ↦
          objectLiftSquareZeroEquivFiber_preserves_iso p x0 V left right isomorphism)) := by
  intro value
  induction value using Quotient.inductionOn with
  | h y =>
    exact congrArg Quotient.mk'' ((objectLiftSquareZeroEquivFiber p x0 V).right_inv y)

/-- Square-zero lift classes are the isomorphism classes of the residue-slice fibre. -/
def liftsSquareZeroEquivIsoClass :
    lifts p (squareZeroToResidue Λ k V) x0 ≃
      (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
        (squareZero Λ k V) where
  toFun := Quotient.map (objectLiftSquareZeroEquivFiber p x0 V)
    (fun {left right} isomorphism ↦
      objectLiftSquareZeroEquivFiber_preserves_iso p x0 V left right isomorphism)
  invFun := Quotient.map (objectLiftSquareZeroEquivFiber p x0 V).symm
    (fun {left right} isomorphism ↦
      objectLiftSquareZeroEquivFiber_symm_preserves_iso p x0 V left right isomorphism)
  left_inv := liftsSquareZeroEquivIsoClass_left_inv p x0 V
  right_inv := liftsSquareZeroEquivIsoClass_right_inv p x0 V

/-- The quotient comparison sends a represented lift to its corresponding fibre class. -/
theorem liftsSquareZeroEquivIsoClass_mk
    (a : ObjectLift p (squareZeroToResidue Λ k V) x0) :
    liftsSquareZeroEquivIsoClass p x0 V (Quotient.mk'' a) =
      Quotient.mk'' (objectLiftSquareZeroEquivFiber p x0 V a) := rfl



/-- The isomorphism-class functor of a residue slice satisfies the second Schlessinger
condition when the original category does. -/
instance instHasSchlessingerH2_fiberIsoClass_overForget [HasSchlessingerS2 p] :
    HasSchlessingerH2
      (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)) := by
  exact instHasSchlessingerH2FiberIsoClassFunctor _

/-- Square-zero lift classes inherit addition from the residue-slice isomorphism classes. -/
instance instAddCommGroup_liftsSquareZero [HasSchlessingerS2 p] :
    AddCommGroup (lifts p (squareZeroToResidue Λ k V) x0) :=
  Equiv.addCommGroup (liftsSquareZeroEquivIsoClass p x0 V)

/-- Square-zero lift classes inherit scalar multiplication from the residue slice. -/
instance instModule_liftsSquareZero [HasSchlessingerS2 p] :
    Module k (lifts p (squareZeroToResidue Λ k V) x0) :=
  Equiv.module k (liftsSquareZeroEquivIsoClass p x0 V)

/-- Expand a square-zero lift class as a sum of its tangent coordinates tensored with
the corresponding finite-basis vectors. -/
private def liftsSquareZeroTensorCoordinatesFun [HasSchlessingerS2 p]
    (value : lifts p (squareZeroToResidue Λ k V) x0) :
    (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
        (dualNumber Λ k) ⊗[k] V :=
  let basis := Module.finBasis k V
  let slice := Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p
  let fibreClass := liftsSquareZeroEquivIsoClass p x0 V value
  ∑ index, (fiberIsoClassFunctor slice).map
    (squareZeroMap (basis.coord index) ≫ (dualNumberIsoSquareZero Λ k).inv)
      fibreClass ⊗ₜ[k] basis index

/-- Tangent-coordinate expansion preserves addition of lift classes. -/
private theorem liftsSquareZeroTensorCoordinates_add [HasSchlessingerS2 p]
    (left right : lifts p (squareZeroToResidue Λ k V) x0) :
    liftsSquareZeroTensorCoordinatesFun p x0 V (left + right) =
      liftsSquareZeroTensorCoordinatesFun p x0 V left +
        liftsSquareZeroTensorCoordinatesFun p x0 V right := sorry

/-- Tangent-coordinate expansion preserves scalar multiplication of lift classes. -/
private theorem liftsSquareZeroTensorCoordinates_smul [HasSchlessingerS2 p]
    (scalar : k) (value : lifts p (squareZeroToResidue Λ k V) x0) :
    liftsSquareZeroTensorCoordinatesFun p x0 V (scalar • value) =
      scalar • liftsSquareZeroTensorCoordinatesFun p x0 V value := sorry

/-- The linear tangent-coordinate expansion of square-zero lift classes. -/
def liftsSquareZeroTensorCoordinates [HasSchlessingerS2 p] :
    lifts p (squareZeroToResidue Λ k V) x0 →ₗ[k]
      (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
          (dualNumber Λ k) ⊗[k] V where
  toFun := liftsSquareZeroTensorCoordinatesFun p x0 V
  map_add' := liftsSquareZeroTensorCoordinates_add p x0 V
  map_smul' := liftsSquareZeroTensorCoordinates_smul p x0 V

/-- The canonical tangent-tensor comparison, transported to square-zero lift classes. -/
def liftsSquareZeroTensorMap [HasSchlessingerS2 p] :
    (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
        (dualNumber Λ k) ⊗[k] V →ₗ[k]
      lifts p (squareZeroToResidue Λ k V) x0 :=
  (Equiv.linearEquiv k (liftsSquareZeroEquivIsoClass p x0 V)).symm.toLinearMap.comp
    (fiberDualTangentTensor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p) V)

/-- Applying the tensor comparison after tangent-coordinate expansion recovers a lift class. -/
private theorem liftsSquareZeroTensorCoordinates_left_inv [HasSchlessingerS2 p] :
    Function.LeftInverse (liftsSquareZeroTensorMap p x0 V)
      (liftsSquareZeroTensorCoordinates p x0 V) := sorry

/-- Tangent-coordinate expansion after the tensor comparison recovers a tangent tensor. -/
private theorem liftsSquareZeroTensorCoordinates_right_inv [HasSchlessingerS2 p] :
    Function.RightInverse (liftsSquareZeroTensorMap p x0 V)
      (liftsSquareZeroTensorCoordinates p x0 V) := sorry

/-- Square-zero lift classes are linearly equivalent to the residue-slice tangent space
tensored with the finite-dimensional square-zero module. -/
def liftsSquareZeroLinearEquiv [HasSchlessingerS2 p] :
    lifts p (squareZeroToResidue Λ k V) x0 ≃ₗ[k]
      (fiberIsoClassFunctor (Over.forget (Fiber.fiberInclusion.obj x0) ⋙ p)).obj
          (dualNumber Λ k) ⊗[k] V :=
  { liftsSquareZeroTensorCoordinates p x0 V with
    invFun := liftsSquareZeroTensorMap p x0 V
    left_inv := liftsSquareZeroTensorCoordinates_left_inv p x0 V
    right_inv := liftsSquareZeroTensorCoordinates_right_inv p x0 V }

/-- The inverse tangent-space equivalence is the canonical tensor-to-lift linear map. -/
theorem liftsSquareZeroLinearEquiv_spec [HasSchlessingerS2 p] :
    (liftsSquareZeroLinearEquiv p x0 V).symm.toLinearMap =
      liftsSquareZeroTensorMap p x0 V := rfl

end CategoryTheory.Functor
