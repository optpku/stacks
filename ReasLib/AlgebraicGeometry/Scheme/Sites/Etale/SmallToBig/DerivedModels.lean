module

public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived

/-!
# Resolution models for large-coefficient comparison mates

For coefficients in a universe containing the site, abelian sheaves form a
Grothendieck category. Its proved injective embeddings, followed by Mathlib's
bounded-below injective resolutions, establish existence of the right derived
functors used by comparison mates. No assumed derived-functor existence is used
to select a new functor. The resulting functor is the existing canonical owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v uA vA w

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig.DerivedModels

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasDerivedCategory.{w} A]

/-- Existence via the proved Grothendieck injective embeddings and the
bounded-below injective-complex right derivability structure. -/
theorem hasRightDerivedFunctor
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive] :
    R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max u v})) := by
  letI : EnoughInjectives (Sheaf J AddCommGrpCat.{max u v}) :=
    AbelianSheaf.enoughInjectives J
  exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

variable [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{max u v})]

/-- The existing right-derived owner, now backed by injective resolutions. -/
abbrev right (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive] :=
  letI := hasRightDerivedFunctor J R
  Adjunction.Derived.Plus.right R

/-- The injective-resolution model uses the existing canonical functor. -/
theorem right_eq (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max u v}))] :
    right J R = Adjunction.Derived.Plus.right R := rfl

/-- The localization comparison of the resolution-backed right derived functor. -/
abbrev rightUnit (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive] :
    R.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ right J R :=
  letI := hasRightDerivedFunctor J R
  Adjunction.Derived.Plus.rightUnit R

/-- On a bounded-below complex of injective sheaves, the localization
comparison identifies the model with termwise application of `R`. -/
theorem rightUnit_isIso_on_injectives
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    (K : HomotopyCategory.Plus (Sheaf J AddCommGrpCat.{max u v}))
    [∀ n : ℤ, Injective (K.obj.as.X n)] :
    IsIso ((rightUnit J R).app K) := by
  letI : EnoughInjectives (Sheaf J AddCommGrpCat.{max u v}) :=
    AbelianSheaf.enoughInjectives J
  letI := hasRightDerivedFunctor J R
  change IsIso ((Adjunction.Derived.Plus.rightUnit R).app K)
  infer_instance

/-- The actual derived adjunction, using the same proved injective source as
the existence theorem. Its unit and counit define the comparison mates. -/
def adjunction (L : A ⥤ₑ Sheaf J AddCommGrpCat.{max u v})
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    (adj : L.obj ⊣ R) : Adjunction.Derived.Plus.left L ⊣ right J R := by
  letI : EnoughInjectives (Sheaf J AddCommGrpCat.{max u v}) :=
    AbelianSheaf.enoughInjectives J
  letI := hasRightDerivedFunctor J R
  exact Adjunction.Derived.Plus.adjunction L R adj

/-- Identification with the legacy derived-adjunction interface. -/
theorem adjunction_eq (L : A ⥤ₑ Sheaf J AddCommGrpCat.{max u v})
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max u v}))]
    (adj : L.obj ⊣ R) :
    adjunction J L R adj = Adjunction.Derived.Plus.adjunction L R adj := rfl

/-- The actual unit agrees with the existing interface, not merely up to an
arbitrary isomorphism of right adjoints. -/
theorem adjunction_unit_eq (L : A ⥤ₑ Sheaf J AddCommGrpCat.{max u v})
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max u v}))]
    (adj : L.obj ⊣ R) :
    (adjunction J L R adj).unit =
      (Adjunction.Derived.Plus.adjunction L R adj).unit := rfl

/-- The actual counit agrees with the existing interface. -/
theorem adjunction_counit_eq (L : A ⥤ₑ Sheaf J AddCommGrpCat.{max u v})
    (R : Sheaf J AddCommGrpCat.{max u v} ⥤ A) [R.Additive]
    [R.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max u v}))]
    (adj : L.obj ⊣ R) :
    (adjunction J L R adj).counit =
      (Adjunction.Derived.Plus.adjunction L R adj).counit := rfl

end AlgebraicGeometry.Scheme.Etale.SmallToBig.DerivedModels

end

end
