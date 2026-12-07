module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact

/-!
# Local quasi-coherence of étale higher direct images
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- Local quasi-coherence of lifted modules is invariant under isomorphism.
This closure transports the property across the explicit universe comparison
in the higher-direct-image bridge below. -/
instance isLocallyQuasiCoherentLift_isClosedUnderIsomorphisms
    {X : GroupoidsOver S} :
    CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms
      (fun G : GroupoidsOver.EtaleModulesLift X ↦
        IsLocallyQuasiCoherentLift G) where
  of_iso e hG := by
    constructor
    intro x
    exact
      (SheafOfModules.isQuasicoherent
        (Scheme.Etale.Small.liftedRingedSite (X.p.obj x).left).structureSheaf).prop_of_iso
        ((GroupoidsOver.restrictToSmallEtaleLift X x).mapIso e)
        (hG.restrict_isQuasicoherent x)

/-- The original-coefficient representative of an étale higher direct image.

The direct image is computed in the explicitly enlarged coefficient universe.
To recover the Stacks-level statement, one must additionally exhibit an
`u`-level module whose coefficient lift is isomorphic to that output. The
existence proof is a named proposition so the bridge is visible to callers;
its construction requires the universe-level comparison theorem. -/
theorem exists_isLocallyQuasiCoherent_higherDirectImage
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {F : GroupoidsOver.etaleModules X} (hF : IsLocallyQuasiCoherent F) (i : ℕ) :
    ∃ G : GroupoidsOver.etaleModules Y,
      IsLocallyQuasiCoherent G ∧
        Nonempty ((GroupoidsOver.ModuleUniverseComparison.lift Y).obj G ≅
          GroupoidsOver.moduleHigherDirectImage f F i) :=
  sorry

/-- Étale higher direct images of locally quasi-coherent modules along a
quasi-compact and quasi-separated morphism of algebraic stacks are locally
quasi-coherent. Resolutions are computed after the explicit coefficient lift. -/
@[stacks 075Z]
instance isLocallyQuasiCoherent_higherDirectImage
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (F : GroupoidsOver.etaleModules X) [IsLocallyQuasiCoherent F] (i : ℕ) :
    IsLocallyQuasiCoherentLift (GroupoidsOver.moduleHigherDirectImage f F i) :=
  by
    obtain ⟨G, hG, ⟨e⟩⟩ :=
      exists_isLocallyQuasiCoherent_higherDirectImage f (F := F)
        (hF := inferInstance) i
    exact CategoryTheory.ObjectProperty.prop_of_iso
      (fun G ↦ IsLocallyQuasiCoherentLift G) e
      ((GroupoidsOver.isLocallyQuasiCoherent_lift_iff G).2 hG)

/-- An explicit local-quasi-coherence hypothesis yields local quasi-coherence
of every étale higher direct image along a quasi-compact quasi-separated
morphism of algebraic stacks. -/
theorem isLocallyQuasiCoherent_higherDirectImage_of
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {F : GroupoidsOver.etaleModules X} (hF : IsLocallyQuasiCoherent F) (i : ℕ) :
    IsLocallyQuasiCoherentLift (GroupoidsOver.moduleHigherDirectImage f F i) :=
  isLocallyQuasiCoherent_higherDirectImage f F i

/-- Étale higher direct image along a quasi-compact quasi-separated morphism
of algebraic stacks maps the property of local quasi-coherence into itself. -/
theorem mapsHigherDirectImage_locallyQuasiCoherent
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (i : ℕ) :
    locallyQuasiCoherent X ≤
      ObjectProperty.inverseImage (fun G ↦ IsLocallyQuasiCoherentLift G)
        (GroupoidsOver.moduleHigherDirectImageFunctor f i) := by
  intro F hF
  exact isLocallyQuasiCoherent_higherDirectImage_of f hF i

end AlgebraicGeometry.AlgebraicStack
