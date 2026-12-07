module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ProjectiveBundle
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative projective spaces

This file provides the reusable abstract model of relative projective space used when a concrete
relative `Proj` construction is not fixed.  Its defining datum is a projective-bundle structure
for the standard finite free module.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjectiveSpaceOver

/-- The standard free rank-`n + 1` module used to model relative projective `n`-space over `S`. -/
@[stacks 01OE "standard module for relative projective space"]
abbrev standardModule (S : Scheme.{u}) (n : ℕ) : S.Modules :=
  SheafOfModules.freeFin (n + 1)

end ProjectiveSpaceOver

/-- A chosen model of relative projective `n`-space over a scheme `S`. -/
@[stacks 01NF "relative projective space"]
structure ProjectiveSpaceOver (S : Scheme.{u}) (n : ℕ) where
  /-- The underlying scheme. -/
  scheme : Scheme.{u}
  /-- The structure morphism to the base. -/
  hom : scheme ⟶ S
  /-- The projective-bundle structure for the standard free module. -/
  isProjectiveBundle :
    Scheme.ProjectiveBundle.Representation hom (ProjectiveSpaceOver.standardModule S n)

/-- Packages a scheme over `S` together with its projective-bundle representation as a chosen
relative projective `n`-space. -/
def ProjectiveSpaceOver.ofRepresentation {S : Scheme.{u}} {n : ℕ} (P : Scheme.{u})
    (π : P ⟶ S)
    (hπ : Scheme.ProjectiveBundle.Representation π (ProjectiveSpaceOver.standardModule S n)) :
    ProjectiveSpaceOver S n :=
  ⟨P, π, hπ⟩

/-- The tautological module on a chosen relative projective space, obtained from its canonical
identity quotient. -/
@[stacks 01VM "tautological module on relative projective space"]
noncomputable abbrev ProjectiveSpaceOver.tautologicalSheaf
    {S : Scheme.{u}} {n : ℕ} (P : ProjectiveSpaceOver S n) : P.scheme.Modules :=
  Scheme.ProjectiveBundle.tautologicalSheaf P.hom P.isProjectiveBundle

/-- The tautological module on a chosen relative projective space is invertible. -/
@[stacks 01VM "invertibility of the relative projective-space tautological module"]
theorem ProjectiveSpaceOver.tautologicalSheaf_isInvertible
    {S : Scheme.{u}} {n : ℕ} (P : ProjectiveSpaceOver S n) :
    Scheme.Modules.Invertible P.tautologicalSheaf :=
  Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible P.hom P.isProjectiveBundle

/-- Over an affine base, a chosen relative projective space agrees with the standard
polynomial `Proj`, including its canonical Serre `O(1)`. The same comparison isomorphism
respects the structure morphism and pulls `O(1)` back to the tautological sheaf.

This is an existence statement, so it does not select comparison data from a representability
theorem. No field or Noetherian hypothesis is needed. -/
@[stacks 01NF "comparison with polynomial Proj and its first twist"]
theorem ProjectiveSpaceOver.exists_iso_standard_with_twistingSheaf_one
    (R : Type u) [CommRing R] {n : ℕ}
    (P : ProjectiveSpaceOver (Spec (CommRingCat.of R)) n) :
    ∃ e : P.scheme ≅ ProjectiveSpace.scheme R n,
      e.hom ≫ ProjectiveSpace.toSpec R n = P.hom ∧
        Nonempty ((Scheme.Modules.pullback e.hom).obj
          (ProjectiveSpace.twistingSheaf R n 1) ≅ P.tautologicalSheaf) := sorry

/-- The base-change model over `Spec R` has a projective-bundle representation and a
comparison with polynomial `Proj` that identifies its tautological sheaf with canonical `O(1)`.
Both the representation and the comparison are asserted in `Prop`, without selecting data. -/
@[stacks 01NF "base-change projective space and its first twist"]
theorem ProjectiveSpace.exists_iso_standard_with_twistingSheaf_one
    (R : Type u) [CommRing R] (n : ℕ) :
    ∃ hπ : Scheme.ProjectiveBundle.Representation
        (ProjectiveSpace.toBase n (Spec (CommRingCat.of R)))
        (ProjectiveSpaceOver.standardModule (Spec (CommRingCat.of R)) n),
      ∃ e : ProjectiveSpace n (Spec (CommRingCat.of R)) ≅ ProjectiveSpace.scheme R n,
        e.hom ≫ ProjectiveSpace.toSpec R n =
            ProjectiveSpace.toBase n (Spec (CommRingCat.of R)) ∧
          Nonempty ((Scheme.Modules.pullback e.hom).obj
            (ProjectiveSpace.twistingSheaf R n 1) ≅
              Scheme.ProjectiveBundle.tautologicalSheaf _ hπ) := by
  obtain ⟨hπ⟩ :=
    ProjectiveSpace.toBase_hasProjectiveBundleRepresentation (Spec (CommRingCat.of R)) n
  exact ⟨hπ, ProjectiveSpaceOver.exists_iso_standard_with_twistingSheaf_one R
    (ProjectiveSpaceOver.ofRepresentation _ _ hπ)⟩

end AlgebraicGeometry
