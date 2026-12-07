module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Local
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedCartier
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Weil
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.Effective

/-!
# Comparing the two Weil divisors of an effective Cartier divisor

Both constructions use the order of the same affine nonzerodivisor equation.
The comparison is coefficientwise and only requires local Noetherianity; the
underlying Weil divisors retain locally finite support.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]
variable [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- A local nonzerodivisor equation computes the Cartier order by the same formula as
`effectiveCartierOrder_spec`. -/
theorem cartierOrder_ofEffectiveCartier_spec (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] (Z : PrimeDivisor X)
    (U : X.affineOpens) (f : Γ(X, U))
    (hξ : Z.genericPoint ∈ (U : X.Opens))
    (hf : f ∈ nonZeroDivisors (Γ(X, U)))
    (hgen : D.ideal U = Ideal.span ({f} : Set (Γ(X, U)))) :
    cartierOrder (cartierDivisor_ofEffectiveCartier D) Z =
      X.ord (algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField
        (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ f)) Z.genericPoint := by
  let hf' := mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors U f hf
  have h := cartierOrder_eq_ord_sub (cartierDivisor_ofEffectiveCartier D) Z U f 1
    hξ (nonZeroDivisors (Γ(X, U))).one_mem (meromorphicUnitOfDenominator f hf')
    (by
      rw [map_one, mul_one, meromorphicUnitOfDenominator_val]
      rfl)
    (cartierDivisor_ofEffectiveCartier_spec D U f hf hgen)
  have h1 : X.ord (1 : X.functionField) Z.genericPoint = 0 :=
    congrArg (fun E : WeilDivisor X ↦ E.coeff Z) (principalWeilDivisor_one X)
  simpa only [map_one, h1, sub_zero] using h

/-- The Cartier and canonical-meromorphic-section paths have equal coefficients. -/
theorem weilDivisor_ofCartier_ofEffectiveCartier_coeff (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] (Z : PrimeDivisor X) :
    (weilDivisor_ofCartier (cartierDivisor_ofEffectiveCartier D)).coeff Z =
      (weilDivisor_ofEffectiveCartier D).coeff Z := by
  obtain ⟨U, f, hξ, hf, hgen⟩ := exists_effectiveCartier_equation_at D Z.genericPoint
  exact (cartierOrder_ofEffectiveCartier_spec D Z U f hξ hf hgen).trans
    (effectiveCartierOrder_spec D Z U f hξ hf hgen).symm

/-- The Cartier path also computes the coefficient as the length-order of the common
nonzerodivisor equation in the prime-divisor local ring. -/
theorem cartierOrder_ofEffectiveCartier_eq_length (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] (Z : PrimeDivisor X)
    (U : X.affineOpens) (f : Γ(X, U))
    (hξ : Z.genericPoint ∈ (U : X.Opens))
    (hf : f ∈ nonZeroDivisors (Γ(X, U)))
    (hgen : D.ideal U = Ideal.span ({f} : Set (Γ(X, U)))) :
    cartierOrder (cartierDivisor_ofEffectiveCartier D) Z =
      ((Ring.ord (X.presheaf.stalk Z.genericPoint)
        (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ f)).toNat : ℤ) := by
  exact (weilDivisor_ofCartier_ofEffectiveCartier_coeff D Z).trans
    (effectiveCartierOrder_eq_length D Z U f hξ hf hgen)

/-- Passing from an effective Cartier divisor through Cartier divisors gives the original
Weil divisor of its canonical meromorphic section. -/
theorem weilDivisor_ofCartier_ofEffectiveCartier (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] :
    weilDivisor_ofCartier (cartierDivisor_ofEffectiveCartier D) =
      weilDivisor_ofEffectiveCartier D := by
  apply WeilDivisor.ext X
  exact weilDivisor_ofCartier_ofEffectiveCartier_coeff D

/-- The comparison with the canonical meromorphic section, without the conditional wrapper
in the original effective-Cartier construction. -/
theorem weilDivisor_ofCartier_ofEffectiveCartier_eq_canonicalSection
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] :
    weilDivisor_ofCartier (cartierDivisor_ofEffectiveCartier D) =
      nonzeroMeromorphicSectionWeilDivisor X (IdealSheafData.associatedSheaf D)
        (Modules.toMeromorphicSection (IdealSheafData.associatedSheaf D)
          (IdealSheafData.canonicalSection D))
        (canonicalSection_toMeromorphicSection_ne_zero D) := by
  rw [weilDivisor_ofCartier_ofEffectiveCartier]
  exact weilDivisor_ofEffectiveCartier_eq_of_ne_zero D _

omit [IsLocallyNoetherian X] [IsIntegral X] in
/-- Two effective Cartier divisors have nonzerodivisor equations on a common affine
neighborhood of any point. No quasi-compactness is needed. -/
theorem exists_effectiveCartier_common_equations_at (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] [IsEffectiveCartierDivisor E.subschemeι]
    (x : X) :
    ∃ (U : X.affineOpens) (f g : Γ(X, U)), x ∈ (U : X.Opens) ∧
      f ∈ nonZeroDivisors (Γ(X, U)) ∧ g ∈ nonZeroDivisors (Γ(X, U)) ∧
      D.ideal U = Ideal.span ({f} : Set (Γ(X, U))) ∧
      E.ideal U = Ideal.span ({g} : Set (Γ(X, U))) := by
  obtain ⟨U, f, hxU, hf, hD⟩ := exists_effectiveCartier_equation_at D x
  obtain ⟨V, g, hxV, hg, hE⟩ := exists_effectiveCartier_equation_at E x
  obtain ⟨W, hW, hxW, hWUV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ (U : X.Opens) ⊓ (V : X.Opens) from ⟨hxU, hxV⟩)
  let i := homOfLE (hWUV.trans inf_le_left)
  let j := homOfLE (hWUV.trans inf_le_right)
  refine ⟨⟨W, hW⟩, X.presheaf.map i.op f, X.presheaf.map j.op g, hxW, ?_, ?_, ?_, ?_⟩
  · exact mem_nonZeroDivisors_of_denominator _
      (X.toLocallyRingedSpace.meromorphicFunctionDenominators.map i.op
        (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors U f hf))
  · exact mem_nonZeroDivisors_of_denominator _
      (X.toLocallyRingedSpace.meromorphicFunctionDenominators.map j.op
        (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors V g hg))
  · have h := D.map_ideal (U := ⟨W, hW⟩) (V := U) i.le
    simp only [hD, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  · have h := E.map_ideal (U := ⟨W, hW⟩) (V := V) j.le
    simp only [hE, Ideal.map_span, Set.image_singleton] at h
    exact h.symm

attribute [local instance] IdealSheafData.isEffectiveCartierDivisor_mul

/-- Product equations give addition of effective Weil coefficients by the same order formula
used in the two-path comparison. -/
theorem effectiveCartierOrder_mul (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] [IsEffectiveCartierDivisor E.subschemeι]
    (Z : PrimeDivisor X)
    (U : X.affineOpens) (f g : Γ(X, U)) (hξ : Z.genericPoint ∈ (U : X.Opens))
    (hf : f ∈ nonZeroDivisors (Γ(X, U))) (hg : g ∈ nonZeroDivisors (Γ(X, U)))
    (hD : D.ideal U = Ideal.span ({f} : Set (Γ(X, U))))
    (hE : E.ideal U = Ideal.span ({g} : Set (Γ(X, U)))) :
    (weilDivisor_ofEffectiveCartier (D * E)).coeff Z =
      (weilDivisor_ofEffectiveCartier D).coeff Z +
        (weilDivisor_ofEffectiveCartier E).coeff Z := by
  have hDE : (D * E).ideal U = Ideal.span ({f * g} : Set (Γ(X, U))) := by
    change D.ideal U * E.ideal U = _
    rw [hD, hE, Ideal.span_singleton_mul_span_singleton]
  rw [effectiveCartierOrder_spec (D * E) Z U (f * g) hξ
      ((nonZeroDivisors (Γ(X, U))).mul_mem hf hg) hDE,
    effectiveCartierOrder_spec D Z U f hξ hf hD,
    effectiveCartierOrder_spec E Z U g hξ hg hE, map_mul, map_mul]
  have hf' := Submonoid.mem_iInf.mp
    (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors U f hf) ⟨Z.genericPoint, hξ⟩
  have hg' := Submonoid.mem_iInf.mp
    (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors U g hg) ⟨Z.genericPoint, hξ⟩
  apply X.ord_mul
  · simpa only [map_zero] using
      (IsFractionRing.injective (X.presheaf.stalk Z.genericPoint) X.functionField).ne
        (mem_nonZeroDivisors_iff_ne_zero.mp hf')
  · simpa only [map_zero] using
      (IsFractionRing.injective (X.presheaf.stalk Z.genericPoint) X.functionField).ne
        (mem_nonZeroDivisors_iff_ne_zero.mp hg')

/-- The Weil divisor of a product of effective Cartier ideals is the sum of their Weil
divisors. -/
theorem weilDivisor_ofEffectiveCartier_mul (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] [IsEffectiveCartierDivisor E.subschemeι] :
    weilDivisor_ofEffectiveCartier (D * E) =
      weilDivisor_ofEffectiveCartier D + weilDivisor_ofEffectiveCartier E := by
  apply WeilDivisor.ext X
  intro Z
  obtain ⟨U, f, g, hξ, hf, hg, hD, hE⟩ :=
    exists_effectiveCartier_common_equations_at D E Z.genericPoint
  exact effectiveCartierOrder_mul D E Z U f g hξ hf hg hD hE

/-- The sum convention for effective Cartier divisors agrees with Weil addition. -/
theorem weilDivisor_ofEffectiveCartier_sum (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] [IsEffectiveCartierDivisor E.subschemeι] :
    weilDivisor_ofEffectiveCartier (effectiveCartierDivisorSum D E) =
      weilDivisor_ofEffectiveCartier D + weilDivisor_ofEffectiveCartier E := by
  exact weilDivisor_ofEffectiveCartier_mul D E

end AlgebraicGeometry.Scheme
