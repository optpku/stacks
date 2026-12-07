module

public import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Localization
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful

@[expose] public section

/-!
# K-Projective Computation of Pointwise Left Derived Values

This leaf turns the K-projective hom-lifting theorem into sourcewise full faithfulness of the
canonical quasi-isomorphism localization. The neutral endpoint API then supplies the initial
identity denominator and the pointwise left-derived computation criterion.
-/

open CategoryTheory Limits ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KProjective

variable {𝒜 : Type u₁} {𝒟' : Type u₂}
  [Category.{v₁} 𝒜] [Abelian 𝒜] [Category.{v₂} 𝒟']

/-- Stacks 064B: a K-projective cochain complex computes the pointwise left-derived value of
every functor out of the homotopy category, with respect to quasi-isomorphisms. -/
@[stacks 064B]
noncomputable instance computesAt
    (F : HomotopyCategory 𝒜 (up ℤ) ⥤ 𝒟') (P : CochainComplex 𝒜 ℤ) [P.IsKProjective] :
    LeftDerived.ComputesAt F (HomotopyCategory.quasiIso 𝒜 (up ℤ))
      ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj P) := by
  let Q := HomotopyCategory.quotient 𝒜 (up ℤ)
  let S := HomotopyCategory.quasiIso 𝒜 (up ℤ)
  letI : S.Q.IsLocalization S := inferInstance
  exact LeftDerived.IdentityDenominator.computesAt
    (F := F) (S := S) (X := Q.obj P)
    (CochainComplex.IsKProjective.fullyFaithfulFrom S.Q P)

/-- A K-projective input computes the actual counit of a pointwise left-derived model.
This proof compares its limit cone with the initial identity denominator. -/
theorem isIso_app
    (F : HomotopyCategory 𝒜 (up ℤ) ⥤ 𝒟')
    [F.HasPointwiseLeftDerivedFunctor (HomotopyCategory.quasiIso 𝒜 (up ℤ))]
    {E : Type*} [Category* E]
    (Q : HomotopyCategory 𝒜 (up ℤ) ⥤ E)
    [Q.IsLocalization (HomotopyCategory.quasiIso 𝒜 (up ℤ))]
    (LF : E ⥤ 𝒟') (α : Q ⋙ LF ⟶ F)
    (hLF : LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso 𝒜 (up ℤ)))
    (P : CochainComplex 𝒜 ℤ) [P.IsKProjective] :
    IsIso (α.app ((HomotopyCategory.quotient 𝒜 (up ℤ)).obj P)) :=
  (LeftDerived.DefinedAt.computesAt_iff_isIso_app_of_hasPointwise F
    (HomotopyCategory.quasiIso 𝒜 (up ℤ)) Q LF α _
    (computesAt F P).toDefinedAt hLF).mp (computesAt F P)

end CategoryTheory.Functor.KProjective
