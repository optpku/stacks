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

/- Lemma 57.13.2: for a field `k` and smooth proper `k`-schemes `X`, `Y`, every
`k`-linear exact fully faithful functor `F : PerfectDerived X ⥤ PerfectDerived Y`
admits a sibling Fourier--Mukai functor whose kernel lies in
`D_perf(𝒪_{X ×_k Y})`. -/
@[stacks 0G0B] #check
  (AlgebraicGeometry.SchemeOverField.PerfectDerived.exists_sibling_perfectFourierMukai :
    ∀ {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Smooth X.hom] [Smooth Y.hom]
    (F : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [cF : F.CommShift ℤ] [F.Full] [F.Faithful]
    (hF_exact : F.IsTriangulatedWith cF),
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩)

end
