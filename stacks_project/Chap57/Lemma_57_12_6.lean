module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.FourierMukai.Sibling
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

/- Lemma 57.12.6: for a field `k` and proper `k`-schemes `X`, `Y` with `X` regular, if
`F, G : PerfectDerived X ⥤ PerfectDerived Y` are `k`-linear exact functors that agree up
to isomorphism on degree-`0` objects coming from coherent `𝒪_X`-modules of support
dimension `0`, `F` is fully faithful, and `G` is a Fourier--Mukai functor with perfect
kernel on `X ×_k Y`, then some Fourier--Mukai functor with perfect kernel on `X ×_k Y`
is a sibling of `F`. -/
@[stacks 0G06] #check
  (AlgebraicGeometry.SchemeOverField.PerfectDerived.exists_perfectFourierMukai_areSiblings :
    ∀ {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Scheme.Regular X.left]
    (F G : PerfectDerived X ⥤ PerfectDerived Y) [F.Linear k] [G.Linear k]
    [cF : F.CommShift ℤ] [cG : G.CommShift ℤ]
    (hF_exact : F.IsTriangulatedWith cF) (hG_exact : G.IsTriangulatedWith cG)
    [F.Full] [F.Faithful]
    (h_agree : ∀ (ℱ : X.left.Modules) [SheafOfModules.IsCoherent ℱ],
      topologicalKrullDim (moduleSupport ℱ) = 0 →
        Nonempty (F.obj (ofCoherentModule X ℱ) ≅ G.obj (ofCoherentModule X ℱ)))
    (hG_fm : IsPerfectFourierMukai G),
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩)

end
