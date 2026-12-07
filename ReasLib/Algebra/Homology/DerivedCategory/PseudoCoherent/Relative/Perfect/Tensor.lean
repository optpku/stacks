module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect

/-!
# Relative perfectness and derived tensor products

This leaf contains the tensor consequences of relative perfectness over a flat, finitely
presented algebra, the domain of the source definition.

@stack 0DHU
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Over a flat `R`-algebra, every perfect object of `D(A)` is perfect relative to `R`. -/
@[stacks 0DHU "perfect objects are relative-perfect over a flat base"]
theorem IsPerfect.isPerfectOver [Module.Flat R A] [Algebra.FinitePresentation R A]
    {K : DerivedCategory (ModuleCat A)} (hK : K.IsPerfect) :
    IsPerfectOver R K := sorry
/- Proof strategy: apply `isPerfectOver_iff`; a perfect object is pseudo-coherent, and a bounded
finite-projective representative restricts to a bounded termwise flat `R`-complex because `A` is
flat over `R`, giving finite Tor dimension. -/

/-- Tensoring a relative-perfect object on the left by a perfect object preserves relative
perfectness. -/
@[stacks 0DHU "tensor stability of relative perfectness"]
theorem IsPerfect.tensor_isPerfectOver
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    {K M : DerivedCategory (ModuleCat A)} (hK : K.IsPerfect) (hM : IsPerfectOver R M) :
    IsPerfectOver R (DerivedTensor.Bifunctor.obj K M) := sorry
/- Proof strategy: split relative perfectness with `isPerfectOver_iff`; use tensor stability of
pseudo-coherence when one factor is perfect, and compute the perfect factor by a bounded
finite-projective model to preserve the finite Tor bound of `M` over `R`. -/

/-- Lemma 15.84.3 (1), Stacks `0DHU`: for a flat finitely presented map `R → A`, every perfect
object of `D(A)` is perfect relative to `R`. -/
@[stacks 0DHU "(1)"]
theorem IsPerfect.isPerfectOver_of_flat_of_finitePresentation
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    {K : DerivedCategory (ModuleCat A)} (hK : K.IsPerfect) :
    IsPerfectOver R K := hK.isPerfectOver
/- Proof strategy: apply `hK.isPerfectOver`; both algebra-map conditions specify the domain of relative perfectness. -/

/-- Lemma 15.84.3 (2), Stacks `0DHU`: for a flat finitely presented map `R → A`, tensoring an
`R`-perfect object on the left by a perfect `A`-complex preserves relative perfectness. -/
@[stacks 0DHU "(2)"]
theorem IsPerfect.tensor_isPerfectOver_of_flat_of_finitePresentation
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    {K M : DerivedCategory (ModuleCat A)} (hK : K.IsPerfect) (hM : IsPerfectOver R M) :
    IsPerfectOver R (DerivedTensor.Bifunctor.obj K M) := hK.tensor_isPerfectOver hM
/- Proof strategy: apply `hK.tensor_isPerfectOver hM`; both algebra-map conditions specify
the domain of relative perfectness. -/

/-- The fixed-right derived tensor model also preserves relative perfectness
when its variable left factor is perfect. -/
@[stacks 0DHU "fixed-right tensor stability of relative perfectness"]
theorem IsPerfect.fixedRightTensor_isPerfectOver
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    {K M : DerivedCategory (ModuleCat A)} (hK : K.IsPerfect) (hM : IsPerfectOver R M) :
    IsPerfectOver R (DerivedTensor.Right.obj K M) := sorry
/- Proof strategy: transport `hK.tensor_isPerfectOver hM` across the canonical comparison between
`DerivedTensor.Right.obj K M` and `DerivedTensor.Bifunctor.obj K M`, then use
`IsPerfectOver.ofIso`. -/

end CategoryTheory.DerivedCategory

end
