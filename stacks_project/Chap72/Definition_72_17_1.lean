module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.EulerCharacteristic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 72.17.1: for a field `k`, an algebraic space `X` proper over `k`, and a
coherent `𝒪_X`-module `F`, the Euler characteristic `χ(X, F)` is the integer
given by the signed finite sum of the dimensions of its cohomology groups. -/
@[stacks 0DN1] #check
  (AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules.eulerCharacteristic :
    ∀ {k : Type u} [Field k] (X : AlgebraicSpace (Spec (CommRingCat.of k)))
      [AlgebraicSpace.Proper (AlgebraicSpace.SchemeRealization.toBase X)]
      (F : AlgebraicSpace.SmallEtale.Modules X)
      [F.IsCoherent], ℤ)

#check
  (AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules.eulerCharacteristic_def :
    ∀ {k : Type u} [Field k] (X : AlgebraicSpace (Spec (CommRingCat.of k)))
      [AlgebraicSpace.Proper (AlgebraicSpace.SchemeRealization.toBase X)]
      (F : AlgebraicSpace.SmallEtale.Modules X)
      [F.IsCoherent],
      AlgebraicSpace.SmallEtale.Modules.eulerCharacteristic X F =
        ∑ᶠ degree : ℕ,
          ((degree : ℤ).negOnePow : ℤ) *
            (Module.finrank k (AlgebraicSpace.SmallEtale.Modules.cohomology F degree) : ℤ))

/- The same invariant is used by the relative Euler-characteristic API. Coherence
on the canonical small étale site follows from coherence on the presentation site. -/
-- Pin the structures used by `HasInjectiveResolutions` and higher direct images.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

#check
  (AlgebraicSpace.SmallEtale.Modules.eulerCharacteristic_toSmallEtaleModules :
    ∀ {k : Type u} [Field k] (X : AlgebraicSpace (Spec (CommRingCat.of k)))
      [AlgebraicSpace.Proper (AlgebraicSpace.SchemeRealization.toBase X)]
      [Abelian X.Modules]
      [Abelian (AlgebraicSpace.ofOver (Over.mk (𝟙 (Spec (CommRingCat.of k))))).Modules]
      [HasInjectiveResolutions X.Modules] (F : X.Modules) [F.IsCoherent],
      AlgebraicSpace.SmallEtale.Modules.eulerCharacteristic X
          ((AlgebraicSpace.Modules.toSmallEtaleModules X).obj F) =
        AlgebraicSpace.eulerCharacteristic (𝟙 (Spec (CommRingCat.of k)))
          (AlgebraicSpace.SchemeRealization.toBase X) F)
