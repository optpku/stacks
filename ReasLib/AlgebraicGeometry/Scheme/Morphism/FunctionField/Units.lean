module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Maps on function-field units

This file provides the map on units induced by a morphism's map on function fields.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The map on function-field units induced by a generic-point-preserving morphism of integral
schemes. -/
noncomputable def functionFieldUnitsMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y]
    (h_generic : f (genericPoint X) = genericPoint Y) :
    Y.functionFieldˣ →* X.functionFieldˣ :=
  Units.map (f.functionFieldMap h_generic)

/-- The underlying value of the induced map on function-field units is obtained by applying
the function-field ring homomorphism. -/
theorem functionFieldUnitsMap_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y]
    (h_generic : f (genericPoint X) = genericPoint Y) (g : Y.functionFieldˣ) :
    (f.functionFieldUnitsMap h_generic g : X.functionField) =
      f.functionFieldMap h_generic (g : Y.functionField) := rfl

/-- In the codimension-one image branch of flat pullback of principal divisors, the
closed fibre of the local map has finite length. The hypotheses are local: no finite-type,
relative-dimension, or catenarity assumption is needed. The source and image codimensions
are explicit; deciding the generic-point/codimension-one branch is a separate step. -/
theorem length_closedFiber_stalkMap_ne_top_of_coheight_eq_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian X] [IsIntegral X] [Flat f]
    (x : X) (hx : Order.coheight x = 1) (hy : Order.coheight (f x) = 1) :
    Module.length (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) ≠ ⊤ := by
  letI := (f.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  letI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
  have hm : IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)) ≠ ⊥ := by
    intro hm
    have hfield := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm
    have hdim : ringKrullDim (Y.presheaf.stalk (f x)) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, hy]
      rfl
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hdim)
  exact Scheme.length_quotient_stalk_ne_top_of_coheight_eq_one x hx _
    ((Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hm)

end AlgebraicGeometry.Scheme.Hom
