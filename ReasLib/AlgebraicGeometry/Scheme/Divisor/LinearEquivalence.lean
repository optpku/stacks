module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Two effective Cartier divisors are linearly equivalent when their associated invertible
modules are isomorphic. -/
def linearlyEquivalent (X : Scheme.{u}) (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] : Prop :=
  Nonempty (D.associatedSheaf ≅ E.associatedSheaf)

/-- Linear equivalence unfolds to isomorphism of the associated invertible modules. -/
theorem linearlyEquivalent_def (X : Scheme.{u}) (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] :
    linearlyEquivalent X D E ↔ Nonempty (D.associatedSheaf ≅ E.associatedSheaf) := sorry

/-- Every effective Cartier divisor is linearly equivalent to itself. -/
theorem linearlyEquivalent_refl (X : Scheme.{u}) (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] :
    linearlyEquivalent X D D := sorry

/-- Linear equivalence of effective Cartier divisors is symmetric. -/
theorem linearlyEquivalent_symm (X : Scheme.{u}) (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] :
    linearlyEquivalent X D E → linearlyEquivalent X E D := sorry

/-- Linear equivalence of effective Cartier divisors is transitive. -/
theorem linearlyEquivalent_trans (X : Scheme.{u}) (D E F : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι]
    [IsEffectiveCartierDivisor F.subschemeι] :
    linearlyEquivalent X D E → linearlyEquivalent X E F → linearlyEquivalent X D F := sorry

/-- On any scheme, linear equivalence of effective Cartier divisors is equality of their
associated Picard classes. -/
theorem linearlyEquivalent_iff_picardClass_eq
    (X : Scheme.{u}) (D E : X.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] :
    linearlyEquivalent X D E ↔
      Scheme.Modules.picardClass D.associatedSheaf =
        Scheme.Modules.picardClass E.associatedSheaf :=
  (Scheme.PicardGroup.picardClass_eq_iff D.associatedSheaf E.associatedSheaf).symm

end AlgebraicGeometry.Scheme.IdealSheafData
