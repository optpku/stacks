module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ClosedImmersion
import StacksCheckRecall

/-!
# Lemma 18.25.1

The generic kernel-annihilation predicate and all closed-immersion consequences are owned in
ReasLib.  The source's two hypotheses remain separate, matching its deliberate choice not to
define a bundled notion of closed immersion for ringed topoi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismOfTopoiIn
open RingedSite.ToposHom.ModulePushforward

noncomputable section

universe uX vX uY vY w

namespace RingedToposClosedImmersionRecall

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : RingedSite.ToposHom X Y)
variable [IsClosedImmersion f.toTopos] [Sheaf.IsLocallySurjective f.directStructureMap]

/- Lemma 18.25.1 (1) (08M3): under the closed-immersion and locally surjective structure-map hypotheses,
module pushforward is exact. -/
@[stacks 08M3 "(1)"]
#check
  (exact_of_closedImmersion f :
    exactFunctor
      (RingedSite.ModuleCat.{w} X) (RingedSite.ModuleCat.{w} Y)
      f.modulePushforward)

/- Lemma 18.25.1 (2) (08M3): under the same hypotheses, module pushforward is fully
faithful. -/
@[stacks 08M3 "(2)"]
#check
  (full_and_faithful f :
    f.modulePushforward.Full ∧ f.modulePushforward.Faithful)

variable (G : RingedSite.ModuleCat.{w} Y)

/- Lemma 18.25.1 (3) (08M3): the essential image consists exactly of module sheaves
annihilated by the kernel of the structure-sheaf map. -/
@[stacks 08M3 "(3)"]
#check
  (mem_essImage_iff_isAnnihilatedByKernel f G :
    f.modulePushforward.essImage G ↔
      SheafOfModules.IsAnnihilatedByKernel
        (F := 𝟭 Y.carrier) (K := Y.siteTopology)
        (R := f.toTopos.ringDirectImage.obj X.structureSheaf) f.directStructureMap G)

end RingedToposClosedImmersionRecall
