module

public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.MeromorphicFunctions
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Local

/-!
# Principal Cartier divisors

A nonzero rational function on an integral scheme defines a Cartier divisor through its
meromorphic unit. On a locally Noetherian integral scheme, its associated Weil divisor is the
principal Weil divisor of the rational function.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

variable [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The principal Cartier divisor associated to a rational function, as the image of its
meromorphic unit in `𝒦_X^⁎ / 𝒪_X^⁎`. -/
def principalCartierDivisor (f : X.functionFieldˣ) : CartierDivisor X :=
  ofMeromorphicUnits X (meromorphicUnitOfFunctionField X f)

/-- A principal Cartier divisor is the cokernel class of the associated meromorphic unit. -/
theorem principalCartierDivisor_eq_ofMeromorphicUnits (f : X.functionFieldˣ) :
    principalCartierDivisor X f =
      ofMeromorphicUnits X (meromorphicUnitOfFunctionField X f) :=
  rfl

/-- The principal Cartier divisor of the unit function is zero. -/
theorem principalCartierDivisor_one : principalCartierDivisor X 1 = 0 := by
  have h := ofMeromorphicUnitsOn_structureUnit (S := X) (U := ⊤) (1 : Γ(X, ⊤)ˣ)
  simpa [principalCartierDivisor, meromorphicUnitOfFunctionField,
    ofMeromorphicUnits_eq_ofMeromorphicUnitsOn_top] using h

/-- The principal Cartier divisor of a product is the sum of the principal Cartier
divisors. -/
theorem principalCartierDivisor_mul (f g : X.functionFieldˣ) :
    principalCartierDivisor X (f * g) =
      principalCartierDivisor X f + principalCartierDivisor X g := by
  exact (congrArg (ofMeromorphicUnits X)
    (map_mul (Units.map (functionFieldToMeromorphicFunctions X).hom.toMonoidHom) f g)).trans
      (ofMeromorphicUnitsOn_mul _ _)

/-- The principal Cartier divisor of an inverse is the negation of the principal Cartier
divisor. -/
theorem principalCartierDivisor_inv (f : X.functionFieldˣ) :
    principalCartierDivisor X f⁻¹ = -principalCartierDivisor X f := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← principalCartierDivisor_mul, inv_mul_cancel, principalCartierDivisor_one]

/-- The Cartier order of a principal Cartier divisor along a prime divisor is the order of
vanishing of the rational function. -/
theorem cartierOrder_principalCartierDivisor [IsLocallyNoetherian X] (f : X.functionFieldˣ)
    (Z : PrimeDivisor X) :
    cartierOrder (principalCartierDivisor X f) Z =
      X.ord (f : X.functionField) Z.genericPoint := by
  have h := cartierOrder_spec (principalCartierDivisor X f) Z
    (U := ⊤) (show Z.genericPoint ∈ (⊤ : X.Opens) from trivial)
    (meromorphicUnitOfFunctionField X f) (by
      change ((cartierDivisorAddSheaf X).1.map (𝟙 (op ⊤)))
        (principalCartierDivisor X f) = _
      rw [(cartierDivisorAddSheaf X).1.map_id]
      rfl)
  rw [h]
  congr 1
  change (functionFieldMeromorphicStalkEquiv X).symm
    (meromorphicGermGenericPoint X (functionFieldToMeromorphicFunctions X f.val)) = f.val
  rw [functionFieldToMeromorphicFunctions_germ]
  exact (functionFieldMeromorphicStalkEquiv X).symm_apply_apply f.val

/-- On a locally Noetherian integral scheme, the Weil divisor associated to the principal Cartier
divisor of a nonzero rational function is its principal Weil divisor. -/
@[stacks 02F7]
theorem weilDivisor_ofCartier_principalCartierDivisor
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]
    [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
      (CategoryTheory.forget CommRingCat.{u})]
    (f : X.functionFieldˣ) :
    weilDivisor_ofCartier (principalCartierDivisor X f) = principalWeilDivisor X f := by
  apply WeilDivisor.ext X
  intro Z
  exact cartierOrder_principalCartierDivisor X f Z

end AlgebraicGeometry.Scheme
