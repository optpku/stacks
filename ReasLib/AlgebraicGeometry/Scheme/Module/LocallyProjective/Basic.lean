module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally projective module sheaves on schemes

Local projectivity of a scheme module requires quasicoherence and projectivity of its sections
over every affine open.  This is a scheme-specific property: its definition intrinsically refers to affine
open subschemes.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module is locally projective when it is quasicoherent and its sections over every
affine open are projective modules over the corresponding ring of functions. -/
@[stacks 05JP]
class IsLocallyProjective (ℱ : X.Modules) : Prop extends ℱ.IsQuasicoherent where
  /-- Projectivity of the sections over a chosen affine open. -/
  affineOpen_projective (U : X.affineOpens) :
    Module.Projective Γ(X, U) Γ(ℱ, U)

/-- A locally projective module has projective sections over every affine open. -/
theorem IsLocallyProjective.projective_sections
    (ℱ : X.Modules) [IsLocallyProjective ℱ]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Projective Γ(X, U) Γ(ℱ, U) :=
  IsLocallyProjective.affineOpen_projective ⟨U, hU⟩

/-- A locally projective module has projective sections on an affine open packaged in
`X.affineOpens`. -/
theorem IsLocallyProjective.projective_sections_affineOpen
    (ℱ : X.Modules) [hℱ : IsLocallyProjective ℱ]
    (U : X.affineOpens) :
    Module.Projective Γ(X, U) Γ(ℱ, U) :=
  hℱ.affineOpen_projective U

/-- Projectivity of sections over an affine open is available to typeclass search from local
projectivity. -/
instance instProjectiveSectionsOfIsLocallyProjective
    (ℱ : X.Modules) [IsLocallyProjective ℱ]
    (U : X.Opens) [Fact (IsAffineOpen U)] :
    Module.Projective Γ(X, U) Γ(ℱ, U) :=
  IsLocallyProjective.projective_sections ℱ U (Fact.out : IsAffineOpen U)

/-- Local projectivity is equivalent to quasicoherence and affine-open sectionwise projectivity. -/
theorem isLocallyProjective_iff
    (ℱ : X.Modules) :
    IsLocallyProjective ℱ ↔
      ℱ.IsQuasicoherent ∧
        ∀ U : X.Opens, IsAffineOpen U → Module.Projective Γ(X, U) Γ(ℱ, U) := by
  constructor
  · intro hℱ
    exact ⟨hℱ.toIsQuasicoherent, IsLocallyProjective.projective_sections ℱ⟩
  · rintro ⟨hqc, hproj⟩
    exact { toIsQuasicoherent := hqc
            affineOpen_projective := fun U => hproj U.1 U.2 }

end AlgebraicGeometry.Scheme.Modules
