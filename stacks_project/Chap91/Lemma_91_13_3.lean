module

public import stacks_project.Chap91.Lemma_91_13_3_Translate
public import stacks_project.Chap91.Lemma_91_13_3_IsoClass
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

/-!
# Principal homogeneous space of first-order ringed-topos solutions

If a diagram 91.13.0.1 admits at least one solution, isomorphism classes of
solutions are principal homogeneous under Ext⁽1⁾(Q NL_{O/O_B}, Q(𝒢[0])).
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening
open SheafOfModules.RingedSite.FirstOrderThickening.Solution
open SheafOfModules.RingedSite.NaiveCotangent
open scoped DerivedExt SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `singleFunctor`, and Ext must share that same derived-category instance.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
-- Local instance justification (defeq pin): the commutative-sheaf presentation uses the same standard derived-category owner, exposed through the site-level spelling.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O_B' O_B O : Sheaf J CommRingCat.{u}}
variable {π : O_B' ⟶ O_B} [Sheaf.IsLocallySurjective π]
variable {hπ : KernelIdeal.IsSquareZero π}
variable {fSharp : O_B ⟶ O}
variable {G : SheafOfModules (ringSheaf J O)}
variable {c :
    hπ.targetModule (KernelIdeal.quotientComparison_isIso π) ⟶
      (restrictionAlong fSharp).obj G}

/- Lemma 91.13.3: a solution is the only additional input. The torsor difference is
   the canonical obstruction and its action is realized by graph-quotient translations. -/
@[stacks 08UK] #check
  (SheafOfModules.RingedSite.FirstOrderThickening.Solution.exists_addTorsor
    (π := π) (hπ := hπ) (fSharp := fSharp) (G := G) (c := c))

-- Based classification, with the same input and with no selected equivalence data.
#check
  (SheafOfModules.RingedSite.FirstOrderThickening.Solution.exists_isoClassEquiv
    (π := π) (hπ := hπ) (fSharp := fSharp) (G := G) (c := c))

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
