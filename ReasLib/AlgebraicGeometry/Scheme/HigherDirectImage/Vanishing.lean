module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.FlatBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension

/-!
# Vanishing of Higher Direct Images

This module records uniform upper bounds for higher direct images along quasi-compact and
quasi-separated morphisms, together with vanishing above the dimension of a fiber of a proper
morphism.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S Y : Scheme.{u}}

namespace HigherDirectImage

/- The finite-cover argument supplies one bound before a base scheme, a
  morphism to it, or a coefficient module is chosen.  The remaining bridge
  from the affine-cover Mayer--Vietoris calculation to the corresponding
  higher-direct-image sheaf after an arbitrary base change is isolated here
  as a proposition, so that the public statements below expose no hidden
  data choice. -/
theorem finite_affine_cover_uniform_vanishing
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S.carrier]
    {m : ℕ} (U : Fin m → S.Opens) (hcover : IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i))
    (hSource : ∀ i, ∃ t : ℕ,
      AffineOpenCover.HasCard ((f ⁻¹ᵁ U i).toScheme) t) :
    ∃ N : ℕ, (∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (ℱ' : (pullback f g : Scheme.{u}).Modules), ℱ'.IsQuasicoherent → ∀ p : ℕ,
      N ≤ p → IsZero (higherDirectImageModule (pullback.snd f g).toShHom ℱ' p)) ∧
    (∀ (ℱ : X.Modules), ℱ.IsQuasicoherent → ∀ p : ℕ,
      N ≤ p → IsZero (higherDirectImageModule f.toShHom ℱ p)) ∧
    (∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (i : Fin m) (V : S'.Opens), IsAffineOpen V → V ≤ g ⁻¹ᵁ U i →
      Functor.HasCohomologicalDimensionLEOn
        (RingedSpace.moduleSectionsAsAbelianFunctor
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace ⊤)
        (RingedSpace.quasiCoherentModuleProperty
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace) ((N : ℤ) - 1)) := by
  sorry

/-- Over a quasi-compact base, the higher direct images along every base change of a
quasi-compact and quasi-separated morphism vanish above one uniform degree. -/
@[stacks 01XJ]
theorem eventually_isZero_after_baseChange
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S.carrier] :
    ∃ n : ℕ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (ℱ' : (pullback f g : Scheme.{u}).Modules), ℱ'.IsQuasicoherent → ∀ p : ℕ, n ≤ p →
      IsZero (higherDirectImageModule (pullback.snd f g).toShHom ℱ' p) := by
  obtain ⟨m, U, hcover, hAffine⟩ := AffineOpenCover.exists_hasCard S
  have hSource : ∀ i, ∃ t : ℕ,
      AffineOpenCover.HasCard ((f ⁻¹ᵁ U i).toScheme) t := by
    intro i
    letI : CompactSpace ((f ⁻¹ᵁ U i).toScheme) :=
      isCompact_iff_compactSpace.mp (f.isCompact_preimage (hAffine i).isCompact)
    exact AffineOpenCover.exists_hasCard _
  obtain ⟨N, hBaseChange, _⟩ := HigherDirectImage.finite_affine_cover_uniform_vanishing
    f U hcover hAffine hSource
  refine ⟨N, ?_⟩
  intro S' g ℱ' hℱ' p hp
  exact hBaseChange g ℱ' hℱ' p hp

/-- Vanishing for every quasicoherent coefficient on the categorical pullback also holds
on any specified cartesian model. The coefficient is pulled back along the inverse of the
canonical comparison, and the identity-base-change map compares the higher direct images. -/
theorem isZero_of_isPullback
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {X' S' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hcart : IsPullback g' f' f g) (p : ℕ)
    (hvanish : ∀ F : (pullback f g : Scheme.{u}).Modules, F.IsQuasicoherent →
      IsZero (higherDirectImageModule (pullback.snd f g).toShHom F p))
    (F : X'.Modules) [F.IsQuasicoherent] :
    IsZero (higherDirectImageModule f'.toShHom F p) := by
  let e := hcart.isoPullback
  let G := (Modules.pullback e.inv).obj F
  have hG : G.IsQuasicoherent := inferInstance
  have hz := hvanish G hG
  have hs : IsPullback e.hom f' (pullback.snd f g) (𝟙 S') :=
    IsPullback.of_horiz_isIso ⟨by simpa [e] using hcart.isoPullback_hom_snd⟩
  let γ := higherDirectImageModuleBaseChangeMap
    (hs.toCommSq.map (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace)) G p
  have hγ : IsIso γ := flatBaseChange_pullback_higherDirectImage_isIso
    e.hom f' (pullback.snd f g) (𝟙 S') hs G p
  let c := (Modules.ringedSpaceEquivalence S').inverse.mapIso (@asIso _ _ _ _ γ hγ)
  have hzScheme : IsZero ((Modules.ringedSpaceEquivalence S').inverse.obj
      (higherDirectImageModule (pullback.snd f g).toShHom G p)) :=
    (Modules.ringedSpaceEquivalence S').inverse.map_isZero hz
  have hz' : IsZero ((Modules.ringedSpaceEquivalence S').functor.obj
      (higherDirectImageModule f'.toShHom ((Modules.pullback e.hom).obj G) p)) :=
    (Modules.ringedSpaceEquivalence S').functor.map_isZero
      (((Modules.pullback (𝟙 S')).map_isZero hzScheme).of_iso c.symm)
  let eF : (Modules.pullback e.hom).obj G ≅ F :=
    (Modules.pullbackComp e.hom e.inv).app F ≪≫
      (Modules.pullbackCongr e.hom_inv_id).app F ≪≫ (Modules.pullbackId X').app F
  exact hz'.of_iso
    ((higherDirectImageModuleFunctor f'.toShHom p).mapIso
      ((Modules.ringedSpaceEquivalence X').functor.mapIso eF)).symm

/-- A fixed uniform higher-direct-image bound controls ordinary sections on the inverse
image of every affine open after every base change. There is no compactness assumption on
`S'`, and the affine open need not lie over a single member of a chosen cover of `S`. -/
theorem affineOpen_sections_hasCohomologicalDimensionLEOn_of_uniform_vanishing
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (N : ℕ)
    (hN : ∀ ⦃T : Scheme.{u}⦄ (h : T ⟶ S)
      (F : (pullback f h : Scheme.{u}).Modules), F.IsQuasicoherent → ∀ p : ℕ,
      N ≤ p → IsZero (higherDirectImageModule (pullback.snd f h).toShHom F p))
    {S' : Scheme.{u}} (g : S' ⟶ S) (V : S'.Opens) (hV : IsAffineOpen V) :
    Functor.HasCohomologicalDimensionLEOn
      (RingedSpace.moduleSectionsAsAbelianFunctor
        (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace ⊤)
      (RingedSpace.quasiCoherentModuleProperty
        (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace) ((N : ℤ) - 1) := by
  let fV := pullback.snd f g ∣_ V
  letI : IsAffine V.toScheme := hV
  have hcart : IsPullback
      ((pullback.snd f g ⁻¹ᵁ V).ι ≫ pullback.fst f g) fV f (V.ι ≫ g) :=
    (isPullback_morphismRestrict (pullback.snd f g) V).flip.paste_horiz
      (IsPullback.of_hasPullback f g)
  intro p hp F hF
  letI : F.IsQuasicoherent := hF
  have hz : IsZero (higherDirectImageModule fV.toShHom F p) :=
    isZero_of_isPullback f _ fV (V.ι ≫ g) hcart p
      (fun G hG => hN (V.ι ≫ g) G hG p (by omega)) F
  let B := V.toScheme.toRingedSpace
  let W₀ := forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen B ⊤)) AddCommGrpCat.{u}
  let e₀ := (Functor.RightDerived.postcompIso
    (RingedSpace.moduleSectionsEvaluationFunctor B ⊤) W₀ 0).app
      (higherDirectImageModule fV.toShHom F p) ≪≫
    (RingedSpace.moduleCohomologyAtOpenForgetIso (X := B) ⊤ 0).app
      (higherDirectImageModule fV.toShHom F p)
  have hzero := (((RingedSpace.moduleSectionsAsAbelianFunctor B ⊤).rightDerived 0).map_isZero
    hz).of_iso e₀.symm
  have hcohom := (AffineSections.isZero_degreeZero_iff fV F p).1 hzero
  let A := (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace
  let W := forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen A ⊤)) AddCommGrpCat.{u}
  let e := (Functor.RightDerived.postcompIso
    (RingedSpace.moduleSectionsEvaluationFunctor A ⊤) W p).app F ≪≫
      (RingedSpace.moduleCohomologyAtOpenForgetIso (X := A) ⊤ p).app F
  exact hcohom.of_iso e

/-- One bound controls both higher direct images and ordinary sections on every affine
inverse image, uniformly under arbitrary base change. In particular the same `N` is available
for truncation arguments before choosing `S'`, `g`, an affine open, or a coefficient module. -/
theorem exists_uniform_vanishing_and_affineOpen_sections_bound
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [CompactSpace S.carrier] :
    ∃ N : ℕ, (∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (F : (pullback f g : Scheme.{u}).Modules), F.IsQuasicoherent → ∀ p : ℕ,
      N ≤ p → IsZero (higherDirectImageModule (pullback.snd f g).toShHom F p)) ∧
      (∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S) (V : S'.Opens), IsAffineOpen V →
        Functor.HasCohomologicalDimensionLEOn
          (RingedSpace.moduleSectionsAsAbelianFunctor
            (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace ⊤)
          (RingedSpace.quasiCoherentModuleProperty
            (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace) ((N : ℤ) - 1)) := by
  obtain ⟨N, hN⟩ := eventually_isZero_after_baseChange f
  exact ⟨N, hN, fun {S'} g V hV =>
    affineOpen_sections_hasCohomologicalDimensionLEOn_of_uniform_vanishing f N hN g V hV⟩

/-- Cover-independent ordinary-sections bound on every affine inverse image after arbitrary
base change. Use `exists_uniform_vanishing_and_affineOpen_sections_bound` when the simultaneous
higher-direct-image bound is also needed. -/
theorem exists_affineOpen_sections_bound_after_baseChange
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [CompactSpace S.carrier] :
    ∃ N : ℕ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S) (V : S'.Opens), IsAffineOpen V →
      Functor.HasCohomologicalDimensionLEOn
        (RingedSpace.moduleSectionsAsAbelianFunctor
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace ⊤)
        (RingedSpace.quasiCoherentModuleProperty
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace) ((N : ℤ) - 1) := by
  obtain ⟨N, _, hN⟩ := exists_uniform_vanishing_and_affineOpen_sections_bound f
  exact ⟨N, hN⟩

/- The same bound controls ordinary sections on every affine open of every base change
  which lies over one of the fixed affine pieces.  This is the consumer-facing interface for
  truncation arguments: the bound is selected before the base change, the affine open, and the
  coefficient module. -/
theorem affineOpen_sections_hasCohomologicalDimensionLEOn_after_baseChange
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S.carrier]
    {m : ℕ} (U : Fin m → S.Opens) (hcover : IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i))
    (hSource : ∀ i, ∃ t : ℕ,
      AffineOpenCover.HasCard ((f ⁻¹ᵁ U i).toScheme) t) :
    ∃ N : ℕ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (i : Fin m) (V : S'.Opens), IsAffineOpen V → V ≤ g ⁻¹ᵁ U i →
      Functor.HasCohomologicalDimensionLEOn
        (RingedSpace.moduleSectionsAsAbelianFunctor
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace ⊤)
        (RingedSpace.quasiCoherentModuleProperty
          (pullback.snd f g ⁻¹ᵁ V).toScheme.toRingedSpace) ((N : ℤ) - 1) := by
  obtain ⟨N, _, _, hSections⟩ := finite_affine_cover_uniform_vanishing
    f U hcover hAffine hSource
  exact ⟨N, hSections⟩

/-- If a proper morphism has a fiber of dimension `d` at `y`, then some affine open
neighborhood of `y` has vanishing higher direct images above degree `d`, uniformly for all
quasicoherent modules on the restricted source. -/
@[stacks 0E7D]
theorem exists_affineOpen_isZero_above_of_proper_of_fiberDimension_eq
    (f : X ⟶ Y) [IsProper f] (y : Y) (d : ℕ)
    (hdim : topologicalKrullDim (f.fiber y) = (d : WithBot ℕ∞)) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V) (_ : y ∈ V),
      ∀ (ℱ : (f ⁻¹ᵁ V).toScheme.Modules) [ℱ.IsQuasicoherent] (i : ℕ), d < i →
        IsZero (RingedSpace.Hom.higherDirectImageModule (f ∣_ V).toShHom ℱ i) := sorry

/-- If a proper morphism has a fiber of dimension `d` at `y`, then on some affine open
neighborhood of `y` its restriction satisfies the complete top-degree base-change property in
degree `d`. -/
@[stacks 0E7D]
theorem exists_affineOpen_topDegreeBaseChange_of_proper_of_fiberDimension_eq
    (f : X ⟶ Y) [IsProper f] (y : Y) (d : ℕ)
    (hdim : topologicalKrullDim (f.fiber y) = (d : WithBot ℕ∞)) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V) (_ : y ∈ V),
      TopDegreeBaseChange (f ∣_ V) d := sorry

/-- If a proper morphism has a fiber of dimension `d` at `y`, then the stalk at `y` of every
quasicoherent higher direct image above degree `d` is zero. -/
@[stacks 0E7D]
theorem stalk_isZero_of_proper_of_fiberDimension_eq
    (f : X ⟶ Y) [IsProper f] (y : Y) (d : ℕ)
    (hdim : topologicalKrullDim (f.fiber y) = (d : WithBot ℕ∞))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) (hi : d < i) :
    IsZero
      (RingedSpace.stalkModuleCat
        (RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ i) y) := sorry

variable {X' Y' : Scheme.{u}}

/-- For a proper morphism with a fiber of dimension at most one, vanishing of the first
higher direct image of the structure sheaf after a cartesian base change through a point over
the given point implies vanishing of the first cohomology of the original fiber. -/
@[stacks 0E7F]
theorem fiberH1_isZero_of_baseChange
    (f : X ⟶ Y) [IsProper f] (y : Y)
    (hdim : topologicalKrullDim (f.fiber y) ≤ (1 : WithBot ℕ∞))
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    (hcart : IsPullback g' f' f g) (y' : Y') (hy : g y' = y)
    (hR1 : IsZero
      (RingedSpace.Hom.higherDirectImageModule f'.toShHom
        (SheafOfModules.unit X'.ringCatSheaf) 1)) :
    IsZero
      (Scheme.Modules.cohomology
        (SheafOfModules.unit (f.fiber y).ringCatSheaf) 1) := sorry

/-- Vanishing of the first higher direct image of the structure sheaf along a proper morphism
implies vanishing of the first cohomology of each fiber of dimension at most one. -/
theorem fiberH1_isZero_of_degreeOne_isZero
    (f : X ⟶ Y) [IsProper f] (y : Y)
    (hdim : topologicalKrullDim (f.fiber y) ≤ (1 : WithBot ℕ∞))
    (hR1 : IsZero
      (RingedSpace.Hom.higherDirectImageModule f.toShHom
        (SheafOfModules.unit X.ringCatSheaf) 1)) :
    IsZero
      (Scheme.Modules.cohomology
        (SheafOfModules.unit (f.fiber y).ringCatSheaf) 1) := sorry

/-- If the fiber of a proper morphism over a point has dimension at most one and vanishing
first cohomology of its structure sheaf, then the first higher direct image of the structure
sheaf vanishes on an open neighborhood of the point, also after every base change. -/
@[stacks 0E7G]
theorem exists_open_structureSheaf_degreeOne_isZero
    (f : X ⟶ Y) [IsProper f] (y : Y)
    (hdim : topologicalKrullDim (f.fiber y) ≤ (1 : WithBot ℕ∞))
    (hH1 : IsZero
      (Scheme.Modules.cohomology (SheafOfModules.unit (f.fiber y).ringCatSheaf) 1)) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsZero
        ((RingedSpace.Hom.higherDirectImageModule f.toShHom
          (SheafOfModules.unit X.ringCatSheaf) 1).over V) ∧
      ∀ {X' Y' : Scheme.{u}}
        (g' : X' ⟶ (f ⁻¹ᵁ V).toScheme) (f' : X' ⟶ Y') (g : Y' ⟶ V),
        IsPullback g' f' (f ∣_ V) g →
          IsZero
            (RingedSpace.Hom.higherDirectImageModule f'.toShHom
              (SheafOfModules.unit X'.ringCatSheaf) 1) := sorry

end HigherDirectImage

/-- Over a quasi-compact base, the higher direct images of quasi-coherent modules along a
quasi-compact and quasi-separated morphism vanish above one degree. -/
@[stacks 01XJ]
theorem eventually_higherDirectImageModule_isZero_of_quasiCompact_base
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S.carrier] :
    ∃ n : ℕ, ∀ (ℱ : X.Modules), ℱ.IsQuasicoherent → ∀ p : ℕ, n ≤ p →
      IsZero (higherDirectImageModule f.toShHom ℱ p) := by
  obtain ⟨N, hN⟩ := HigherDirectImage.eventually_isZero_after_baseChange f
  refine ⟨N, ?_⟩
  intro F hF p hp
  letI : F.IsQuasicoherent := hF
  -- For the identity square, `hcart.isoPullback.inv` is `pullback.fst f (𝟙 S)`.
  -- The cartesian-model transport pulls back F along this canonical morphism and
  -- compares its higher direct image; it does not identify the two module categories.
  exact HigherDirectImage.isZero_of_isPullback f (𝟙 X) f (𝟙 S)
    IsPullback.of_id_fst p (fun G hG => hN (𝟙 S) G hG p hp) F

/-- A qcqs scheme has one cohomological-dimension bound for abelian-valued
global sections on all quasicoherent module sheaves. The bound depends only on
a finite affine cover, before the coefficient sheaf is supplied. -/
theorem exists_moduleSectionsAsAbelian_cohomologicalDimension
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, Functor.HasCohomologicalDimensionLEOn
        (RingedSpace.moduleSectionsAsAbelianFunctor X.toRingedSpace ⊤)
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1) := by
  obtain ⟨m, U, hcover, hAffine⟩ := AffineOpenCover.exists_hasCard X
  refine ⟨AffineOpenCover.cohomologyBound U, ?_⟩
  intro p hp F hF
  letI : F.IsQuasicoherent := hF
  have hcompact : ∀ i, CompactSpace (U i : Scheme) := by
    intro i
    letI : IsAffine (U i : Scheme) := hAffine i
    infer_instance
  have hseparated : ∀ i, (U i : Scheme).IsSeparated := by
    intro i
    letI : IsAffine (U i : Scheme) := hAffine i
    infer_instance
  have hz := AffineOpenCover.globalCohomology_isZero_of_finiteCover
    X U hcover hcompact hseparated F p (by omega)
  let V := forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊤))
    AddCommGrpCat.{u}
  let e := (Functor.RightDerived.postcompIso
    (RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤) V p).app F ≪≫
      (RingedSpace.moduleCohomologyAtOpenForgetIso (X := X.toRingedSpace) ⊤ p).app F
  exact hz.of_iso e

end AlgebraicGeometry.Scheme
