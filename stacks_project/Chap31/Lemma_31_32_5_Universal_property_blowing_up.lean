module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.UniversalProperty
import StacksCheckRecall

universe u

/- Lemma 31.32.5 (Universal property blowing up): the blowup of a closed subscheme of `X` is
terminal among schemes over `X` on which the inverse image of the center is an effective Cartier
divisor. -/
@[stacks 0806]
#check
  (AlgebraicGeometry.effectiveCartierPullbackOverCategory.blowupObjectIsTerminal_of_reesPresentation :
    ∀ {X X' : AlgebraicGeometry.Scheme.{u}} (I : X.IdealSheafData)
      (b : X' ⟶ X)
      (P : AlgebraicGeometry.Scheme.Hom.ReesPresentation b I),
      letI : AlgebraicGeometry.IsBlowup b I := P.isBlowup
      CategoryTheory.Limits.IsTerminal
        (AlgebraicGeometry.effectiveCartierPullbackOverCategory.blowupObject I b))
