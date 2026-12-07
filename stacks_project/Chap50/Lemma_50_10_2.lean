module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Exact
import StacksCheckRecall

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry
open RingedSpace.DeRham.PuncturedLineBundle

noncomputable section

universe u

/- Lemma 50.10.2: for an invertible module `ℒ` on `X`, the canonical residue sequence
`0 ⟶ Ωᐧ_[X/S] ⟶ Ωᐧ_[L⋆/S, 0] ⟶ Ωᐧ_[X/S]⟦-1⟧ ⟶ 0` is short exact. -/
@[stacks 0FUF] #check (puncturedLineBundleSequence_shortExact :
  ∀ {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
    [Scheme.Modules.Invertible ℒ]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
    [Scheme.IsRelativeSpectrumOver P],
      (canonicalSequence f ℒ P).ShortExact)
