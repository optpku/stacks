module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

@[expose] public section

/-!
# Derived pullback-pushforward adjunctions on ringed sites

`moduleDerivedAdjunction` retains the construction from the composite-derived pair condition.
`moduleDerivedAdjunctionOfEverywhereDefined` instead constructs the adjunction from source-defined
values on the specified module localization models, with unit and counit compatible with the
ordinary adjunction.  Its comparisons are induced by the derived structure maps.

`exists_moduleDerivedAdjunction` states the existence and canonical compatibility of the
adjunction from just the individual derived-functor certificates, as in Stacks 07A6 and 09T5.
Its remaining proof obligation is kept in Prop and is not used to select adjunction data.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace DerivedAdjunction

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- The two absolute-derived conditions required to form the canonical adjunction between total
derived module pullback and pushforward. -/
@[stacks 07A6 "ringed-site total-derived adjunction pair"]
abbrev HasPair (f : Hom X Y)
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.HasLeftDerivedFunctor
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)] : Prop :=
  CategoryTheory.Adjunction.TotalDerived.HasPair
    (G := (modulePullback.{z} f).mapHomotopyCategory (up ℤ))
    (F := (modulePushforward.{z} f).mapHomotopyCategory (up ℤ))
    (ModuleQis.{z} Y) (ModuleQis.{z} X)
    (L1 := moduleLocalization.{z} Y) (L2 := moduleLocalization.{z} X)

end DerivedAdjunction

section

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}} (f : Hom X Y)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [(f.modulePushforward.{z}).IsRightAdjoint]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]

/-- The total derived functors are adjoint, compatibly with the ordinary adjunction and the
derived structure maps. Unlike the data construction below, this assertion does not assume
the composite-derived pair condition. -/
@[stacks 07A6 "existence of the compatible derived pullback-pushforward adjunction",
  stacks 09T5 "derived adjoints for module sheaves"]
theorem exists_moduleDerivedAdjunction :
    ∃ adj : modulePullbackDerived.{z} f ⊣ modulePushforwardDerived.{z} f,
      (∀ K : ModuleHomotopy.{z} Y,
        adj.unit.app ((moduleLocalization.{z} Y).obj K) ≫
            (modulePushforwardDerived.{z} f).map
              (((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
                (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app K) =
          (moduleLocalization.{z} Y).map
              ((Adjunction.mapHomotopyCategoryAdjunction
                (modulePullbackPushforwardAdjunction.{z} f)).unit.app K) ≫
            ((modulePushforwardToDerived.{z} f).totalRightDerivedUnit
              (moduleLocalization.{z} X) (ModuleQis.{z} X)).app
                (((modulePullback.{z} f).mapHomotopyCategory (up ℤ)).obj K)) ∧
      (∀ K : ModuleHomotopy.{z} X,
        (modulePullbackDerived.{z} f).map
            (((modulePushforwardToDerived.{z} f).totalRightDerivedUnit
              (moduleLocalization.{z} X) (ModuleQis.{z} X)).app K) ≫
            adj.counit.app ((moduleLocalization.{z} X).obj K) =
          ((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
              (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app
                (((modulePushforward.{z} f).mapHomotopyCategory (up ℤ)).obj K) ≫
            (moduleLocalization.{z} X).map
              ((Adjunction.mapHomotopyCategoryAdjunction
                (modulePullbackPushforwardAdjunction.{z} f)).counit.app K)) := sorry

/-- The compatible derived adjunction on the existing module-derived categories, from
source-definedness of both homotopy-to-derived functors.  This construction does not require
`DerivedAdjunction.HasPair`; it transports the canonical localization adjunction using the
specified module localization functors and their derived structure maps. -/
@[stacks 07A6, stacks 09T5]
noncomputable def moduleDerivedAdjunctionOfEverywhereDefined
    [Functor.RightDerived.EverywhereDefined
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)] :
    modulePullbackDerived.{z} f ⊣ modulePushforwardDerived.{z} f :=
  CategoryTheory.Adjunction.TotalDerived.fromEverywhereDefined
    (Adjunction.mapHomotopyCategoryAdjunction
      (modulePullbackPushforwardAdjunction.{z} f))
    (ModuleQis.{z} Y) (ModuleQis.{z} X)
    (moduleLocalization.{z} Y) (moduleLocalization.{z} X)

/-- The source-defined module-derived unit is compatible with the ordinary adjunction. -/
@[stacks 07A6, stacks 09T5]
theorem moduleDerivedAdjunctionOfEverywhereDefined_unit_fac_app
    [Functor.RightDerived.EverywhereDefined
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
    (K : ModuleHomotopy.{z} Y) :
    (moduleDerivedAdjunctionOfEverywhereDefined.{z} f).unit.app
        ((moduleLocalization.{z} Y).obj K) ≫
      (modulePushforwardDerived.{z} f).map
        (((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
          (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app K) =
    (moduleLocalization.{z} Y).map
        ((Adjunction.mapHomotopyCategoryAdjunction
          (modulePullbackPushforwardAdjunction.{z} f)).unit.app K) ≫
      ((modulePushforwardToDerived.{z} f).totalRightDerivedUnit
        (moduleLocalization.{z} X) (ModuleQis.{z} X)).app
          (((modulePullback.{z} f).mapHomotopyCategory (up ℤ)).obj K) :=
  CategoryTheory.Adjunction.TotalDerived.fromEverywhereDefined_unit_fac_app
    (Adjunction.mapHomotopyCategoryAdjunction
      (modulePullbackPushforwardAdjunction.{z} f))
    (ModuleQis.{z} Y) (ModuleQis.{z} X)
    (moduleLocalization.{z} Y) (moduleLocalization.{z} X) K

/-- The source-defined module-derived counit is compatible with the ordinary adjunction. -/
@[stacks 07A6, stacks 09T5]
theorem moduleDerivedAdjunctionOfEverywhereDefined_counit_fac_app
    [Functor.RightDerived.EverywhereDefined
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
    (K : ModuleHomotopy.{z} X) :
    (modulePullbackDerived.{z} f).map
        (((modulePushforwardToDerived.{z} f).totalRightDerivedUnit
          (moduleLocalization.{z} X) (ModuleQis.{z} X)).app K) ≫
      (moduleDerivedAdjunctionOfEverywhereDefined.{z} f).counit.app
        ((moduleLocalization.{z} X).obj K) =
    ((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
        (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app
          (((modulePushforward.{z} f).mapHomotopyCategory (up ℤ)).obj K) ≫
      (moduleLocalization.{z} X).map
        ((Adjunction.mapHomotopyCategoryAdjunction
          (modulePullbackPushforwardAdjunction.{z} f)).counit.app K) :=
  CategoryTheory.Adjunction.TotalDerived.fromEverywhereDefined_counit_fac_app
    (Adjunction.mapHomotopyCategoryAdjunction
      (modulePullbackPushforwardAdjunction.{z} f))
    (ModuleQis.{z} Y) (ModuleQis.{z} X)
    (moduleLocalization.{z} Y) (moduleLocalization.{z} X) K

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the derived adjunction counit using a specified representative of
ordinary pushforward and its augmentation. The right side uses the actual
ordinary adjunction counit and the canonical left-derived structure map. -/
@[reassoc]
theorem moduleDerivedAdjunctionOfEverywhereDefined_counit_augmentation
    [Functor.RightDerived.EverywhereDefined
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [Functor.LeftDerived.EverywhereDefined
      (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
    (K : ModuleHomotopy.{z} X) (P : ModuleHomotopy.{z} Y)
    (ε : P ⟶ ((modulePushforward.{z} f).mapHomotopyCategory (up ℤ)).obj K) :
    (modulePullbackDerived.{z} f).map ((moduleLocalization.{z} Y).map ε) ≫
      (modulePullbackDerived.{z} f).map
        (((modulePushforwardToDerived.{z} f).totalRightDerivedUnit
          (moduleLocalization.{z} X) (ModuleQis.{z} X)).app K) ≫
      (moduleDerivedAdjunctionOfEverywhereDefined.{z} f).counit.app
        ((moduleLocalization.{z} X).obj K) =
    ((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
      (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).app P ≫
      (modulePullbackToDerived.{z} f).map ε ≫
      (moduleLocalization.{z} X).map
        ((Adjunction.mapHomotopyCategoryAdjunction
          (modulePullbackPushforwardAdjunction.{z} f)).counit.app K) := by
  rw [moduleDerivedAdjunctionOfEverywhereDefined_counit_fac_app f K]
  have h := ((modulePullbackToDerived.{z} f).totalLeftDerivedCounit
    (moduleLocalization.{z} Y) (ModuleQis.{z} Y)).naturality ε
  simpa only [Functor.comp_map, modulePullbackDerived, Category.assoc] using
    congrArg (fun a ↦ a ≫ (moduleLocalization.{z} X).map
      ((Adjunction.mapHomotopyCategoryAdjunction
        (modulePullbackPushforwardAdjunction.{z} f)).counit.app K)) h


/-- The canonical adjunction between total derived module pullback and pushforward, from an
explicit absolute-derived pair certificate. -/
@[stacks 07A6 "derived pullback-pushforward adjunction"]
noncomputable def moduleDerivedAdjunction [DerivedAdjunction.HasPair.{z} f] :
    modulePullbackDerived.{z} f ⊣ modulePushforwardDerived.{z} f :=
  CategoryTheory.Adjunction.TotalDerived.HasPair.derived
    (Adjunction.mapHomotopyCategoryAdjunction
      (modulePullbackPushforwardAdjunction.{z} f))
      (ModuleQis.{z} Y) (ModuleQis.{z} X)

/- The short name above is the canonical owner.  The descriptive spelling below preserves an
established name; it carries no additional data and inherits the same explicit
`DerivedAdjunction.HasPair` certificate. -/

/-- The canonical derived pullback--pushforward adjunction under its descriptive spelling. -/
@[stacks 07A6 "derived pullback-pushforward adjunction bridge"]
noncomputable abbrev modulePullbackDerivedPushforwardAdjunction
    [DerivedAdjunction.HasPair.{z} f] :
    modulePullbackDerived.{z} f ⊣ modulePushforwardDerived.{z} f :=
  moduleDerivedAdjunction.{z} f

/-- The derived adjunction does not depend on the supplied proof of the absolute-derived pair
condition. -/
@[stacks 07A6 "derived adjunction proof independence"]
theorem DerivedAdjunction.eq (h₁ h₂ : DerivedAdjunction.HasPair.{z} f) :
    -- Local instance justification (instance diamond): compare the adjunction data selected by
    -- two proofs of the same pair condition without choosing a global proof.
    (letI := h₁; moduleDerivedAdjunction.{z} f) =
      (letI := h₂; moduleDerivedAdjunction.{z} f) := rfl

/-- Derived inverse image is a left adjoint as soon as both derived functors exist. -/
theorem modulePullbackDerived_isLeftAdjoint :
    (modulePullbackDerived.{z} f).IsLeftAdjoint := by
  obtain ⟨adj, _, _⟩ := exists_moduleDerivedAdjunction.{z} f
  exact adj.isLeftAdjoint

/-- Derived direct image is a right adjoint as soon as both derived functors exist. -/
theorem modulePushforwardDerived_isRightAdjoint :
    (modulePushforwardDerived.{z} f).IsRightAdjoint := by
  obtain ⟨adj, _, _⟩ := exists_moduleDerivedAdjunction.{z} f
  exact adj.isRightAdjoint

end

end RingedSite.Hom
