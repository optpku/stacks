module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of flat modules on ringed sites

Module pullback along an arbitrary morphism of ringed sites preserves flat objects.  It also
preserves a short exact sequence whenever the quotient is flat.  These properties belong to the
canonical `RingedSite.Hom.modulePullback`, rather than to a presentation by a raw continuous
functor and an unbundled structure map.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w

namespace SheafOfModules.RingedSite.IsFlat

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JD AddCommGrpCat.{w}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪C : Sheaf JC CommRingCat.{w}}
variable {𝒪D : Sheaf JD CommRingCat.{w}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JC 𝒪C)
  (RingedSite.ofCommRingSheaf JD 𝒪D))
variable [(RingedSite.Hom.modulePushforward f).IsRightAdjoint]

/-- Lemma 18.39.1 (05VD): pullback along an arbitrary morphism of ringed sites preserves flat
module sheaves. -/
@[stacks 05VD, stacks 0H97 "ringed-space specialization"]
instance modulePullback (M : ringedSiteModuleCategory JD 𝒪D) [IsFlat 𝒪D M] :
    IsFlat 𝒪C ((RingedSite.Hom.modulePullback f).obj M) := sorry

end SheafOfModules.RingedSite.IsFlat

namespace RingedSite.Hom

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JD AddCommGrpCat.{w}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪C : Sheaf JC CommRingCat.{w}}
variable {𝒪D : Sheaf JD CommRingCat.{w}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JC 𝒪C)
  (RingedSite.ofCommRingSheaf JD 𝒪D))
variable [(RingedSite.Hom.modulePushforward f).IsRightAdjoint]

/-- Lemma 18.39.4 (0G6R): module pullback preserves a short exact sequence whose quotient term
is flat. -/
@[stacks 0G6R]
theorem map_shortExact_of_flat_X₃
    (S : ShortComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory JD 𝒪D))
    (hS : S.ShortExact)
    [SheafOfModules.RingedSite.IsFlat 𝒪D S.X₃] :
    (S.map (RingedSite.Hom.modulePullback f)).ShortExact := sorry

end RingedSite.Hom
