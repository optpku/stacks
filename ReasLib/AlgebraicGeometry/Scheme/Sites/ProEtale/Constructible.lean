module

public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.Topology.Stratification.Partition
public import Mathlib.Topology.Constructible
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open TopologicalSpace
open Topology

universe u v w z

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/-- Auxiliary stratification predicate relative to supplied restriction and local-constancy
operations. Every affine open must admit a finite partition into constructible locally closed
subschemes on which the supplied restrictions satisfy the supplied predicate.
The module-sheaf definition is `IsConstructibleProEtaleModule`. -/
def IsConstructibleProEtale
    {D : Type w} [Category.{v} D]
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf (ProEt.topology X) D → Sheaf (ProEt.topology Y) D)
    (locallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf (ProEt.topology Y) D → Prop)
    (F : Sheaf (ProEt.topology X) D) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
      ∀ (s : Q.toSet),
        Topology.IsConstructible (s : Set U.toScheme) ∧
          let T : LocallyCloseds U.toScheme :=
            ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
          locallyConstant (restrict (Scheme.LocallyClosedReduction.ι T ≫ U.ι) F)

/-- The predicate `IsConstructibleProEtale` is equivalent to its affine finite-stratification
criterion. -/
theorem isConstructibleProEtale_iff
    {D : Type w} [Category.{v} D]
    (restrict : ∀ {Y : Scheme.{u}} (_ : Y ⟶ X),
      Sheaf (ProEt.topology X) D → Sheaf (ProEt.topology Y) D)
    (locallyConstant : ∀ {Y : Scheme.{u}},
      Sheaf (ProEt.topology Y) D → Prop)
    (F : Sheaf (ProEt.topology X) D) :
    IsConstructibleProEtale restrict locallyConstant F ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
          ∀ (s : Q.toSet),
            Topology.IsConstructible (s : Set U.toScheme) ∧
              let T : LocallyCloseds U.toScheme :=
                ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
              locallyConstant (restrict (Scheme.LocallyClosedReduction.ι T ≫ U.ι) F) := sorry

/-- For a Noetherian ring `Λ`, a module-valued pro-étale sheaf is constructible when every
affine open admits a finite constructible locally closed stratification on which the canonical
small pro-étale inverse images are locally constant with finite-type module models. -/
abbrev IsConstructibleProEtaleModule
    {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
    [∀ Y : Scheme.{u}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{z} Λ)]
    [∀ (Y : Scheme.{u}) (U : Y.ProEt),
      HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{z} Λ)]
    [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{z} Λ),
      (ProEt.baseChange f).op.HasLeftKanExtension P]
    (F : Sheaf (ProEt.topology X) (ModuleCat.{z} Λ)) : Prop :=
  IsConstructibleProEtale (fun {_} f ↦ ProEt.moduleRestrict f)
    (fun {_} G ↦ IsFiniteTypeLocallyConstantModule G) F

end CategoryTheory.Sheaf
