module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap.Linear.Bundled
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of module Cech comparisons

For a morphism `f : X ⟶ Y`, both vertical arrows in the comparison square are canonical and
`Γ(Y, 𝒪_Y)`-linear.  The Cech map uses a bundled refinement of the inverse-image cover, while the
global-sections map restricts the `Γ(X, 𝒪_X)`-action along
`Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.  Thus the canonical ambient category is
`D⁺(ModuleCat (globalSectionsRing Y))`.

Both horizontal arrows are fixed before the change-of-space data: on each ringed space they
are the resolution-induced comparison `Comparison.canonical` of Tag 01EQ. The target arrow is
its image under derived restriction of scalars, transported by the actual Čech realization
bridge. Thus a square carries only a proof of compatibility, with no fresh comparison choices.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.Comparison

variable {X Y : RingedSpace.{u}}

/-- The coefficient-natural comparison type for a bundled cover of `Y`. -/
@[stacks 01FD "source coefficient-natural Cech comparison type"]
abbrev SourceComparison (𝒱 : OpenCover.{u} Y.carrier) : Type _ :=
  ModuleCech.Comparison (X := Y) (⊤ : Opens Y.carrier)
    (Opens.Cover.overFamily ⊤ 𝒱 𝒱.isCover.iSup_eq_top)

/-- The coefficient-natural comparison type for the target Cech functor, with scalars restricted
to `Γ(Y, 𝒪_Y)`. -/
@[stacks 01FD "target coefficient-natural Cech comparison type"]
abbrev TargetComparison (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier) : Type _ :=
  FMap.Linear.Bundled.derivedTargetFunctor f 𝒰 ⟶
    (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
      Module.Derived.GlobalSections.Bounded.restricted f)

/-- The fixed 01EQ comparison associated with a bundled cover. Its value depends only on
that ringed space and cover, not on any change-of-space square. -/
noncomputable def canonicalSource (𝒱 : OpenCover.{u} Y.carrier) : SourceComparison 𝒱 :=
  canonical (⊤ : Opens Y.carrier)
    (Opens.Cover.overFamily ⊤ 𝒱 𝒱.isCover.iSup_eq_top)
    (Opens.Cover.coversTop_overFamily ⊤ 𝒱 𝒱.isCover.iSup_eq_top)

namespace TargetComparison

/-- Restrict the scalars of a fixed comparison on `X`, using the canonical realization bridge.
This construction is independent of the cover on `Y` and of the refinement and coefficient map. -/
noncomputable def ofComparison (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier)
    (comparison : SourceComparison 𝒰) : TargetComparison f 𝒰 :=
  (FMap.Linear.Bundled.targetDerivedRestrictionIso f 𝒰).hom ≫
    Functor.whiskerRight comparison _ ≫
    (Functor.associator _ _ _).hom

/-- The target horizontal arrow of 01FD is the scalar restriction of the fixed 01EQ comparison
on `X`, rather than an independently normalized comparison. -/
noncomputable def canonical (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier) :
    TargetComparison f 𝒰 :=
  ofComparison f 𝒰 (canonicalSource 𝒰)


/-- A target comparison is normalized when every coefficient component is invertible in degree
zero.  This is a certificate for reuse, rather than a uniqueness assertion. -/
@[stacks 01FD "degree-zero target comparison certificate"]
def IsNormalized {f : X ⟶ Y} {𝒰 : OpenCover.{u} X.carrier}
    (comparison : TargetComparison f 𝒰) : Prop :=
  ∀ F : X.Modules,
    IsIso ((DerivedCategory.Plus.homologyFunctor
      (ModuleCat (globalSectionsRing Y)) 0).map (comparison.app F))

end TargetComparison

/-- Compatibility of the fixed 01EQ horizontal comparisons with the canonical change-of-space
maps in `D⁺(ModuleCat (globalSectionsRing Y))`. There are no comparison data fields to choose. -/
@[stacks 01FD "module-linear derived Cech comparison square"]
structure FMapSquare
    (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier) (𝒱 : OpenCover.{u} Y.carrier)
    (r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰)
    {G : Y.Modules} {F : X.Modules}
    (φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F) : Prop where
  /-- The fixed target retains the degree-zero invertibility certificate. -/
  targetNormalized : TargetComparison.IsNormalized (TargetComparison.canonical f 𝒰)
  /-- The fixed comparisons intertwine the specified Čech and derived-global-sections maps. -/
  comm : CommSq (CategoryTheory.NatTrans.app (canonicalSource 𝒱) G)
    (FMap.Linear.Bundled.derivedMap f 𝒰 𝒱 r φ)
    (Module.Derived.GlobalSections.Bounded.mapOfFMap f φ)
    (CategoryTheory.NatTrans.app (TargetComparison.canonical f 𝒰) F)

namespace FMapSquare

variable {f : X ⟶ Y} {𝒰 : OpenCover.{u} X.carrier} {𝒱 : OpenCover.{u} Y.carrier}
    {r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰}
    {G : Y.Modules} {F : X.Modules}
    {φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F}

/-- The source of every square with this cover is the same fixed 01EQ comparison. -/
noncomputable abbrev source (_square : FMapSquare f 𝒰 𝒱 r φ) : SourceComparison 𝒱 :=
  canonicalSource 𝒱

/-- The target of every square is the scalar restriction of the same fixed comparison on `X`. -/
noncomputable abbrev target (_square : FMapSquare f 𝒰 𝒱 r φ) : TargetComparison f 𝒰 :=
  TargetComparison.canonical f 𝒰

/-- The fixed source satisfies the full resolution normalization of 01EQ. -/
theorem sourceNormalized (square : FMapSquare f 𝒰 𝒱 r φ) :
    ModuleCech.Comparison.IsNormalized (X := Y) (⊤ : Opens Y.carrier)
      (Opens.Cover.overFamily ⊤ 𝒱 𝒱.isCover.iSup_eq_top) square.source :=
  canonical_isNormalized _ _ _

/-- Lemma 20.15.1 (Tag 01FD): the horizontal arrows are the already fixed comparisons of 01EQ,
with the comparison on `X` restricted along `Γ(Y,𝒪_Y) → Γ(X,𝒪_X)`. -/
@[stacks 01FD "module-linear derived change-of-space Cech square"]
theorem nonempty
    (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier) (𝒱 : OpenCover.{u} Y.carrier)
    (r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰)
    {G : Y.Modules} {F : X.Modules}
    (φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F) :
    Nonempty (FMapSquare f 𝒰 𝒱 r φ) := sorry

/-- Naturality for the fixed horizontal maps, without a square witness parameter. -/
theorem canonical_comm
    (f : X ⟶ Y) (𝒰 : OpenCover.{u} X.carrier) (𝒱 : OpenCover.{u} Y.carrier)
    (r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰)
    {G : Y.Modules} {F : X.Modules}
    (φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F) :
    CommSq (CategoryTheory.NatTrans.app (canonicalSource 𝒱) G)
      (FMap.Linear.Bundled.derivedMap f 𝒰 𝒱 r φ)
      (Module.Derived.GlobalSections.Bounded.mapOfFMap f φ)
      (CategoryTheory.NatTrans.app (TargetComparison.canonical f 𝒰) F) := by
  obtain ⟨square⟩ := nonempty f 𝒰 𝒱 r φ
  exact square.comm

/-- Applying homology in any integral degree to a module-linear derived comparison square gives
a commutative square of `Γ(Y, 𝒪_Y)`-modules. -/
@[stacks 01FD "homology of the module-linear change-of-space Cech square"]
theorem homology_comm
    {f : X ⟶ Y} {𝒰 : OpenCover.{u} X.carrier} {𝒱 : OpenCover.{u} Y.carrier}
    {r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰}
    {G : Y.Modules} {F : X.Modules}
    {φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F}
    (square : FMapSquare f 𝒰 𝒱 r φ) (i : ℤ) :
    CommSq
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) i).map
        (CategoryTheory.NatTrans.app square.source G))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) i).map
          (FMap.Linear.Bundled.derivedMap f 𝒰 𝒱 r φ))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) i).map
          (Module.Derived.GlobalSections.Bounded.mapOfFMap f φ))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) i).map
        (CategoryTheory.NatTrans.app square.target F)) :=
  (DerivedCategory.Plus.homologyFunctor
    (ModuleCat (globalSectionsRing Y)) i).map_commSq square.comm

/-- The nonnegative-degree specialization of `homology_comm`, matching the ordinary Cech
cohomological grading in Lemma 20.15.1. -/
@[stacks 01FD "degreewise module-linear change-of-space Cech square"]
theorem degree_comm
    {f : X ⟶ Y} {𝒰 : OpenCover.{u} X.carrier} {𝒱 : OpenCover.{u} Y.carrier}
    {r : OpenCover.Refinement (𝒱.comap f.hom.base.hom) 𝒰}
    {G : Y.Modules} {F : X.Modules}
    {φ : G ⟶ (RingedSpace.Hom.pushforward f).obj F}
    (square : FMapSquare f 𝒰 𝒱 r φ) (p : ℕ) :
    CommSq
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) (p : ℤ)).map
        (CategoryTheory.NatTrans.app square.source G))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) (p : ℤ)).map
          (FMap.Linear.Bundled.derivedMap f 𝒰 𝒱 r φ))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) (p : ℤ)).map
          (Module.Derived.GlobalSections.Bounded.mapOfFMap f φ))
      ((DerivedCategory.Plus.homologyFunctor
        (ModuleCat (globalSectionsRing Y)) (p : ℤ)).map
        (CategoryTheory.NatTrans.app square.target F)) :=
  homology_comm square (p : ℤ)

end FMapSquare

end AlgebraicGeometry.RingedSpace.ModuleCech.Comparison
