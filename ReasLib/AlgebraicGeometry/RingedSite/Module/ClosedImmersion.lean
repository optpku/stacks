module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.KernelAnnihilation
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Topos.ClosedImmersion.Exactness
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules under a closed immersion of ringed topoi

The underlying morphism of topoi is assumed to be a closed immersion, while the structure-sheaf
map is separately assumed to be locally surjective for full faithfulness and the essential-image
statement. The module API uses the canonical `RingedSite.ToposHom.modulePushforward` for
arbitrary morphisms of ringed topoi, and retains its site-presented counterpart for site callers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom.ModulePushforward

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vX, z}]
variable (f : X.Hom Y)

/-- The base functor is continuous with the certificate stored in the ringed-site morphism. -/
-- Local instance justification (defeq pin): pin continuity to f.base_isContinuous so IsAnnihilatedByKernel elaborates with the certificate stored in f.structureSheafMap.
local instance baseIsContinuous : f.base.IsContinuous Y.siteTopology X.siteTopology :=
  f.base_isContinuous
variable [PreservesFiniteLimits (f.sheafPullback (A := Type z))]

/-- Module pushforward is exact when the underlying morphism of topoi is a closed immersion;
epimorphy of the structure map is not needed. -/
@[stacks 08M3 "(1)"]
theorem exact_of_closedImmersion [IsClosedImmersion f.toMorphismOfTopoi] :
    exactFunctor
      (ModuleCat.{z} X) (ModuleCat.{z} Y)
      f.modulePushforward.{z} := sorry

/-- Module pushforward is full when the underlying topos morphism is a closed immersion and the
structure-sheaf map is locally surjective. -/
instance full_of_closedImmersion_of_isLocallySurjective
    [IsClosedImmersion f.toMorphismOfTopoi]
    [Sheaf.IsLocallySurjective f.structureSheafMap] :
    f.modulePushforward.{z}.Full := sorry

/-- Module pushforward is faithful when the underlying topos morphism is a closed immersion and
the structure-sheaf map is locally surjective. -/
instance faithful_of_closedImmersion_of_isLocallySurjective
    [IsClosedImmersion f.toMorphismOfTopoi]
    [Sheaf.IsLocallySurjective f.structureSheafMap] :
    f.modulePushforward.{z}.Faithful := sorry

/-- Module pushforward is fully faithful when the underlying topos morphism is a closed immersion
and the structure-sheaf map is locally surjective. -/
@[stacks 08M3 "(2)"]
noncomputable def fullyFaithful_of_closedImmersion_of_isLocallySurjective
    [IsClosedImmersion f.toMorphismOfTopoi]
    [Sheaf.IsLocallySurjective f.structureSheafMap] :
    f.modulePushforward.{z}.FullyFaithful :=
  .ofFullyFaithful f.modulePushforward

/-- The essential image of module pushforward consists exactly of the target module sheaves
annihilated by the kernel of the structure-sheaf map. -/
@[stacks 08M3 "(3)"]
theorem mem_essImage_iff_isAnnihilatedByKernel
    [IsClosedImmersion f.toMorphismOfTopoi]
    [Sheaf.IsLocallySurjective f.structureSheafMap]
    (G : ModuleCat.{z} Y) :
    f.modulePushforward.{z}.essImage G ↔
      SheafOfModules.IsAnnihilatedByKernel f.structureSheafMap G := sorry

end RingedSite.Hom.ModulePushforward

namespace RingedSite.ToposHom.ModulePushforward

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]

set_option backward.isDefEq.respectTransparency false in
/-- Faithfulness of direct image on underlying sheaves implies faithfulness of module direct
image. No surjectivity assumption on the structure map is needed for this part of 08M3. -/
theorem faithful_of_faithful (f : ToposHom X Y) [f.toTopos.pushforward.Faithful] :
    f.modulePushforward.Faithful := by
  let UX := Sheaf.InternalModule.ToInternal.underlying X.structureSheaf
  let UY := Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf
  have hUX : UX.Faithful := by
    constructor
    intro M N g h e
    ext U m
    exact CategoryTheory.congr_fun (CategoryTheory.congr_app
      ((sheafToPresheaf _ _).congr_map e) U) m
  letI := hUX
  exact Functor.Faithful.of_comp_iso (F := f.modulePushforward) (G := UY)
    (forgetIso f)

/-- Module pushforward along a closed immersion of topoi is exact, independently of
surjectivity of the structure-sheaf map. -/
@[stacks 08M3 "(1), arbitrary ringed-topos morphism"]
theorem exact_of_closedImmersion (f : ToposHom X Y)
    [IsClosedImmersion f.toTopos] :
    exactFunctor (ModuleCat.{w} X) (ModuleCat.{w} Y) f.modulePushforward := sorry

/-- Module pushforward is full and faithful for a closed immersion of topoi with locally
surjective structure-sheaf map. The two conclusions are properties, rather than a choice of
inverse on morphisms. -/
@[stacks 08M3 "(2), arbitrary ringed-topos morphism"]
theorem full_and_faithful (f : ToposHom X Y)
    [IsClosedImmersion f.toTopos] [Sheaf.IsLocallySurjective f.directStructureMap] :
    f.modulePushforward.Full ∧ f.modulePushforward.Faithful := sorry

/-- Under the hypotheses of 08M3, the essential image consists exactly of modules
annihilated by the kernel of the direct-image structure map. -/
@[stacks 08M3 "(3), arbitrary ringed-topos morphism"]
theorem mem_essImage_iff_isAnnihilatedByKernel (f : ToposHom X Y)
    [IsClosedImmersion f.toTopos] [Sheaf.IsLocallySurjective f.directStructureMap]
    (G : ModuleCat.{w} Y) :
    f.modulePushforward.essImage G ↔
      SheafOfModules.IsAnnihilatedByKernel
        (F := 𝟭 Y.carrier) (K := Y.siteTopology)
        (R := f.toTopos.ringDirectImage.obj X.structureSheaf) f.directStructureMap G := sorry

end RingedSite.ToposHom.ModulePushforward
