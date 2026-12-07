module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Regular
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.EssentialImage
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.Sibling
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.Regularity
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Sibling

import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

section BoundedCoherentComparison

variable {k : Type u} [Field k] (X : SchemeOverField k)
  [Scheme.Regular X.left]
  [HasDerivedCategory.{u + 1} (RingedSpace.Coh X.left.toRingedSpace)]

/-- The canonical bounded coherent comparison, restricted to perfect objects on a
regular scheme. The underlying object and map are those of the derived coherent
inclusion; no inverse of an equivalence is selected. -/
def boundedCoherentToPerfect :
    DerivedCategory.Bounded (RingedSpace.Coh X.left.toRingedSpace) ⥤ PerfectDerived X :=
  (RingedSpace.ModuleDerived.perfect (X := X.left.toRingedSpace)).lift
    (DerivedCategory.Bounded.ι ⋙
      (SheafOfModules.isCoherent X.left.ringCatSheaf).ι.mapDerivedCategory)
    (fun K ↦ RingedSpace.ModuleDerived.isPerfect_of_boundedCoherentCohomology_of_regular _
      (DerivedCategory.CohomologyIn.Comparison.obj_mem
        (SheafOfModules.isCoherent X.left.ringCatSheaf) K.obj)
      (DerivedCategory.Bounded.CohomologyIn.Comparison.Ambient.obj_mem
        (SheafOfModules.isCoherent X.left.ringCatSheaf) K))

@[reducible] instance boundedCoherentToPerfect_commShift : (boundedCoherentToPerfect X).CommShift ℤ := by
  unfold boundedCoherentToPerfect
  infer_instance

instance boundedCoherentToPerfect_isTriangulated :
    (boundedCoherentToPerfect X).IsTriangulated := by
  dsimp only [boundedCoherentToPerfect, boundedCoherentToPerfect_commShift]
  exact ObjectProperty.isTriangulated_lift _ _ _

/-- Full faithfulness comes from the existing bounded coherent comparison,
without choosing its inverse. -/
instance boundedCoherentToPerfect_full [IsNoetherian X.left] :
    (boundedCoherentToPerfect X).Full := by
  let P := SheafOfModules.isCoherent X.left.ringCatSheaf
  letI : (DerivedCategory.Bounded.CohomologyIn.Comparison.functor P).IsEquivalence :=
    Scheme.coherentBoundedComparisonIsEquivalence X.left
  exact Functor.Full.of_comp_faithful_iso
    (F := boundedCoherentToPerfect X) (G := inclusion X)
    (H := DerivedCategory.Bounded.CohomologyIn.Comparison.functor P ⋙
      DerivedCategory.Bounded.CohomologyIn.ambient P) (Iso.refl _)

instance boundedCoherentToPerfect_faithful [IsNoetherian X.left] :
    (boundedCoherentToPerfect X).Faithful := by
  let P := SheafOfModules.isCoherent X.left.ringCatSheaf
  letI : (DerivedCategory.Bounded.CohomologyIn.Comparison.functor P).IsEquivalence :=
    Scheme.coherentBoundedComparisonIsEquivalence X.left
  exact Functor.Faithful.of_comp_iso
    (F := boundedCoherentToPerfect X) (G := inclusion X)
    (H := DerivedCategory.Bounded.CohomologyIn.Comparison.functor P ⋙
      DerivedCategory.Bounded.CohomologyIn.ambient P) (Iso.refl _)

/-- Essential surjectivity uses the existing comparison only inside a proof of
the Prop-valued property; the comparison functor itself selects no preimages. -/
instance boundedCoherentToPerfect_essSurj [IsNoetherian X.left] :
    (boundedCoherentToPerfect X).EssSurj where
  mem_essImage K := by
    let P := SheafOfModules.isCoherent X.left.ringCatSheaf
    letI : (DerivedCategory.Bounded.CohomologyIn.Comparison.functor P).IsEquivalence :=
      Scheme.coherentBoundedComparisonIsEquivalence X.left
    obtain ⟨hc, hb⟩ :=
      RingedSpace.ModuleDerived.IsPerfect.boundedCoherentCohomology_of_regular K.obj K.property
    let T : DerivedCategory.Bounded.CohomologyIn P := ⟨⟨K.obj, hb⟩, hc⟩
    obtain ⟨L, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (DerivedCategory.Bounded.CohomologyIn.Comparison.functor P) T
    exact ⟨L, ⟨ObjectProperty.isoMk _
      ((DerivedCategory.Bounded.CohomologyIn.ambient P).mapIso e)⟩⟩

instance boundedCoherentToPerfect_isEquivalence [IsNoetherian X.left] :
    (boundedCoherentToPerfect X).IsEquivalence where

/-- The canonical comparison identifies the bounded degree-zero inclusion with
the existing coherent realization in the perfect category. -/
def boundedCoherentToPerfect_singleIso :
    DerivedCategory.Bounded.singleFunctor (RingedSpace.Coh X.left.toRingedSpace) 0 ⋙
        boundedCoherentToPerfect X ≅ coherentFunctor X :=
  NatIso.ofComponents
    (fun ℱ ↦ ObjectProperty.isoMk _
      (((SheafOfModules.isCoherent X.left.ringCatSheaf).ι.mapDerivedCategorySingleFunctor
        0).app ℱ))
    (fun f ↦ by
      apply ObjectProperty.hom_ext
      exact ((SheafOfModules.isCoherent X.left.ringCatSheaf).ι.mapDerivedCategorySingleFunctor
        0).hom.naturality f)

variable {X} {Y : SchemeOverField k}

/-- Transport perfect-category siblings along the canonical bounded coherent
comparison. Exactness is with respect to the supplied shift comparisons, as in
the bounded-derived sibling owner (Stacks 0FZT and 0FZZ). -/
theorem areSiblings_boundedCoherent
    (F G : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [G.Linear k] [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (hF : F.HasTriangulatedStructure) (hG : G.HasTriangulatedStructure)
    (h : areSiblings F G hF hG) :
    Functor.areSiblings (boundedCoherentToPerfect X ⋙ F)
      (boundedCoherentToPerfect X ⋙ G) := by
  obtain ⟨e⟩ := h.1
  exact ⟨⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (boundedCoherentToPerfect_singleIso X) F ≪≫ e ≪≫
      Functor.isoWhiskerRight (boundedCoherentToPerfect_singleIso X).symm G ≪≫
      Functor.associator _ _ _⟩,
    fun K ↦ h.2 ((boundedCoherentToPerfect X).obj K)⟩

end BoundedCoherentComparison

/-- For a field `k` and proper `k`-schemes `X`, `Y` with `X` regular, if
`F, G : PerfectDerived X ⥤ PerfectDerived Y` are `k`-linear exact functors that agree up
to isomorphism on degree-`0` objects coming from coherent `𝒪_X`-modules of support
dimension `0`, `F` is fully faithful, and `G` is a Fourier--Mukai functor with perfect
kernel on `X ×_k Y`, then some Fourier--Mukai functor with perfect kernel on `X ×_k Y`
is a sibling of `F`. -/
theorem exists_perfectFourierMukai_areSiblings
    {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Scheme.Regular X.left]
    (F G : PerfectDerived X ⥤ PerfectDerived Y) [F.Linear k] [G.Linear k]
    [cF : F.CommShift ℤ] [cG : G.CommShift ℤ]
    (hF_exact : F.IsTriangulatedWith cF) (hG_exact : G.IsTriangulatedWith cG)
    [F.Full] [F.Faithful]
    (h_agree : ∀ (ℱ : X.left.Modules) [SheafOfModules.IsCoherent ℱ],
      topologicalKrullDim (moduleSupport ℱ) = 0 →
        Nonempty (F.obj (ofCoherentModule X ℱ) ≅ G.obj (ofCoherentModule X ℱ)))
    (hG_fm : IsPerfectFourierMukai G) :
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩ :=
  sorry

/-- For a field `k` and smooth proper `k`-schemes `X`, `Y`, every
`k`-linear exact fully faithful functor `F : PerfectDerived X ⥤ PerfectDerived Y`
admits a sibling Fourier--Mukai functor with a perfect kernel on `X ×_k Y`. -/
theorem exists_sibling_perfectFourierMukai
    {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Smooth X.hom] [Smooth Y.hom]
    (F : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [cF : F.CommShift ℤ] [F.Full] [F.Faithful]
    (hF_exact : F.IsTriangulatedWith cF) :
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩ :=
  sorry

/-- The bounded-derived form of Stacks 0G0B, using the canonical coherent
comparison. Its sibling conclusion is the hypothesis used by the bounded-derived
uniqueness theorems, including Stacks 0G01. Shift comparisons for the transform
are quantified together with exactness for those same comparisons inside this
Prop-valued existence proof. -/
theorem exists_sibling_perfectFourierMukai_boundedCoherent
    {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{u + 1} (RingedSpace.Coh X.left.toRingedSpace)]
    (F : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [cF : F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulated),
      Functor.areSiblings (boundedCoherentToPerfect X ⋙ F)
        (boundedCoherentToPerfect X ⋙ Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) := by
  have hF : F.HasTriangulatedStructure :=
    ⟨inferInstance, (show F.IsTriangulated from inferInstance)⟩
  obtain ⟨K, hlin, cG, hcG, h⟩ := exists_sibling_perfectFourierMukai X Y F
    (show F.IsTriangulated from inferInstance)
  letI := hlin
  letI := cG
  letI : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulated := hcG
  exact ⟨K, hlin, cG, hcG, areSiblings_boundedCoherent F _ hF ⟨cG, hcG⟩ h⟩

/-- For a field `k` and smooth proper `k`-schemes `X`, `Y`, every
`k`-linear exact equivalence `F : PerfectDerived X ⥤ PerfectDerived Y` admits a sibling
Fourier--Mukai functor whose kernel is perfect on `X ×_k Y` and which is itself
an equivalence. -/
@[stacks 0G0D]
theorem exists_equivalence_sibling_perfectFourierMukai
    {k : Type u} [Field k] (X Y : SchemeOverField k)
    [IsProper X.hom] [IsProper Y.hom] [Smooth X.hom] [Smooth Y.hom]
    (F : PerfectDerived X ⥤ PerfectDerived Y)
    [F.Linear k] [cF : F.CommShift ℤ] [F.IsEquivalence]
    (hF_exact : F.IsTriangulatedWith cF) :
    ∃ (K : @RingedSpace.ModuleDerived.Perfect (Limits.pullback X.hom Y.hom).toRingedSpace)
      (_ : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).Linear k)
      (cT : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).CommShift ℤ)
      (hT_exact : (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsTriangulatedWith cT),
      areSiblings F (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K) ⟨cF, hF_exact⟩ ⟨cT, hT_exact⟩ ∧
        (Scheme.FourierMukai.perfectNoetherian X.hom Y.hom K).IsEquivalence :=
  sorry

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
