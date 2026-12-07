module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.FourierMukai.Sibling

import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

/- Proposition 57.13.4: for a field `k` and smooth proper `k`-schemes `X`, `Y`, every
`k`-linear exact equivalence `F : PerfectDerived X ⥤ PerfectDerived Y` admits a sibling
Fourier--Mukai functor whose kernel lies in `D_perf(𝒪_{X ×_k Y})` and which is itself
an equivalence. -/
@[stacks 0G0D] #check
  (AlgebraicGeometry.SchemeOverField.PerfectDerived.exists_equivalence_sibling_perfectFourierMukai :
    ∀ {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Smooth X.hom] [Smooth Y.hom]
    (F : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [cF : F.CommShift ℤ] [F.IsEquivalence]
    (hF_exact : F.IsTriangulatedWith cF),
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩ ∧
        (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsEquivalence)

end
