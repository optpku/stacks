module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratingSections.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Stalk
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Morphisms to projective spectra from graded section maps

A grading-preserving homomorphism from a Veronese ring to the tensor-power section ring of an
invertible module determines a morphism to the corresponding positive-degree open of a projective
spectrum.  Compatibility is expressed using coherent comparisons of twists with tensor powers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

namespace Proj.DegreeOpenFactorization

/-- A graded section map is compatible with a degree-open factorization and a line-bundle
isomorphism when a coherent twist comparison induces the given map in every degree and its
degree-one component is the inverse canonical tensor-power identification. The heterogeneous
equality accounts for the source twist indexed by `1 * x.degree` rather than `x.degree`. -/
def SectionMapCompatible (P : ProjTwistPresentation 𝒜)
    (x : Proj.DegreeOpenFactorization 𝒜 Y) (ℒ : Y.Modules)
    (ψ : GradedRing.Veronese 𝒜 x.degree →+* RingedSpace.GradedSections.ring ℒ)
    (α : lineBundle 𝒜 P x ≅ ℒ) : Prop :=
  ∃ comparison : TwistComparison 𝒜 P x,
    HEq (comparison.iso 1) (RingedSpace.TensorPower.oneIso (lineBundle 𝒜 P x)).symm ∧
    ∀ n (a : GradedRing.Veronese.degree 𝒜 x.degree n),
      (AddCommGrpCat.Hom.hom
          (psiDegreeMap 𝒜 P x comparison n ≫
            Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso α n).hom)) a =
        (ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 x.degree) n a)) n

/-- Compatibility with a degree-open factorization is equivalent to the existence of a coherent
twist comparison normalized in degree one whose transported degree maps agree with the given
graded map. -/
theorem sectionMapCompatible_iff (P : ProjTwistPresentation 𝒜)
    (x : Proj.DegreeOpenFactorization 𝒜 Y) (ℒ : Y.Modules)
    (ψ : GradedRing.Veronese 𝒜 x.degree →+* RingedSpace.GradedSections.ring ℒ)
    (α : lineBundle 𝒜 P x ≅ ℒ) :
    SectionMapCompatible 𝒜 P x ℒ ψ α ↔
      ∃ comparison : TwistComparison 𝒜 P x,
        HEq (comparison.iso 1) (RingedSpace.TensorPower.oneIso (lineBundle 𝒜 P x)).symm ∧
        ∀ n (a : GradedRing.Veronese.degree 𝒜 x.degree n),
          (AddCommGrpCat.Hom.hom
              (psiDegreeMap 𝒜 P x comparison n ≫
                Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso α n).hom)) a =
            (ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 x.degree) n a)) n := Iff.rfl

end Proj.DegreeOpenFactorization

/-- A homomorphism from a Veronese ring to a tensor-power section ring preserves degree when a
homogeneous input has zero component in every different degree. -/
def veroneseSectionMapPreservesDegree (d : ℕ) (ℒ : Y.Modules)
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ) : Prop :=
  ∀ n (a : GradedRing.Veronese.degree 𝒜 d n) ⦃m : ℕ⦄, m ≠ n →
    (ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n a)) m = 0

/-- The degree-one image of a Veronese section map, regarded as a family of global sections of
the underlying invertible module. -/
noncomputable def veroneseDegreeOneSectionFamily (d : ℕ) (ℒ : Y.Modules)
    [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ) :
    𝒜 d → ℒ.sections :=
  fun a ↦
    SheafOfModules.sectionsMap (RingedSpace.TensorPower.oneIso ℒ).hom
      (RingedSpace.sectionFromTop (RingedSpace.TensorPower.sheaf ℒ 1)
        ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) 1
          (Eq.mp (congrArg (fun i : ℕ ↦ ↥(𝒜 i)) (Nat.one_mul d).symm) a))) 1))

/-- The degree-one image of a Veronese section map generates the invertible module. -/
def veroneseDegreeOneImageGenerates (d : ℕ) (ℒ : Y.Modules)
    [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ) : Prop :=
  Epi ((ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ))

/-- Generation by the degree-one image is equivalent to epimorphy of the associated evaluation
map from the free module. -/
theorem veroneseDegreeOneImageGenerates_iff (d : ℕ) (ℒ : Y.Modules)
    [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ) :
    veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ ↔
      Epi ((ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ)) := Iff.rfl

namespace VeroneseClassifier

variable (d : ℕ) (ℒ : Y.Modules) [Scheme.Modules.Invertible ℒ]
variable (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)

/-- The actual open where the image of the chosen degree-one element is a basis. -/
def sectionOpen (f : 𝒜 d) : Y.Opens :=
  RingedSpace.sectionNonvanishingOpen Y.toRingedSpace ℒ
    (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ f)

/-- Division by powers of a section, on the slice site over its nonvanishing open.
The only inverse used here is the inverse of the specified section morphism. -/
def powerDivision (f : 𝒜 d) (n : ℕ) :
    (RingedSpace.TensorPower.sheaf ℒ n).over (sectionOpen 𝒜 d ℒ ψ f) ≅
      (SheafOfModules.unit Y.ringCatSheaf).over (sectionOpen 𝒜 d ℒ ψ f) := by
  let U := sectionOpen 𝒜 d ℒ ψ f
  let R := SheafOfModules.RingedSite.Localization.restriction Y.sheaf U
  let hR := SheafOfModules.RingedSite.Localization.restrictionMonoidal Y.sheaf U
  let e : ℒ.over U ≅ 𝟙_ (SheafOfModules (Y.ringCatSheaf.over U)) :=
    (RingedSpace.SectionNonvanishing.trivialization Y.toRingedSpace ℒ
      (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ f)).symm ≪≫
    R.mapIso (RingedSpace.unitIsoTensorUnit Y.toRingedSpace) ≪≫
    (@Functor.Monoidal.εIso _ _ _ _ _ _ R hR).symm
  exact R.mapIso (RingedSpace.TensorPower.monoidalComparison.iso ℒ n).symm ≪≫
    (@Functor.Monoidal.tensorPowerIso
      Y.Modules (SheafOfModules (Y.ringCatSheaf.over U))
      SheafOfModules.instCategory SheafOfModules.instCategory
      (RingedSpace.modulesMonoidalCategory Y.toRingedSpace) _ R hR ℒ n).symm ≪≫
    tensorPowerMapIso e n ≪≫
    tensorPowerWithDegreeZeroSelfIso
      (Iso.refl (𝟙_ (SheafOfModules (Y.ringCatSheaf.over U)))) n ≪≫
    (@Functor.Monoidal.εIso _ _ _ _ _ _ R hR) ≪≫
    R.mapIso (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).symm

set_option backward.isDefEq.respectTransparency false in
/-- Division by the zeroth power is the canonical identification with the structure
module, independently of the denominator (including on an empty nonvanishing open). -/
theorem powerDivision_zero (f : 𝒜 d) :
    powerDivision 𝒜 d ℒ ψ f 0 = Iso.refl _ := by
  let U := sectionOpen 𝒜 d ℒ ψ f
  let R := SheafOfModules.RingedSite.Localization.restriction Y.sheaf U
  let hR := SheafOfModules.RingedSite.Localization.restrictionMonoidal Y.sheaf U
  let e := @Functor.Monoidal.εIso _ _ _ _ _ _ R hR
  let u := R.mapIso (RingedSpace.unitIsoTensorUnit Y.toRingedSpace)
  change u ≪≫ e.symm ≪≫ Iso.refl _ ≪≫ Iso.refl _ ≪≫ e ≪≫ u.symm = Iso.refl _
  rw [Iso.refl_trans, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.self_symm_id]

/-- On every allowed subopen, zeroth-power division leaves the structure section unchanged. -/
theorem powerDivision_zero_apply (f : 𝒜 d) (W : Y.Opens)
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ f)
    (s : (RingedSpace.TensorPower.sheaf ℒ 0).val.obj (op W)) :
    (powerDivision 𝒜 d ℒ ψ f 0).hom.val.app
      (op (Over.mk (homOfLE hW))) s = s := by
  rw [powerDivision_zero]
  rfl

/-- The inverse zeroth-power division also leaves every local structure section unchanged. -/
theorem powerDivision_zero_inv_apply (f : 𝒜 d) (W : Y.Opens)
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ f)
    (s : (SheafOfModules.unit Y.ringCatSheaf).val.obj (op W)) :
    (powerDivision 𝒜 d ℒ ψ f 0).inv.val.app
      (op (Over.mk (homOfLE hW))) s = s := by
  rw [powerDivision_zero]
  rfl

/-- Zeroth-power division commutes with restriction between arbitrary allowed subopens. -/
theorem powerDivision_zero_restrict (f : 𝒜 d) (W Z : Y.Opens)
    (hW : W ≤ sectionOpen 𝒜 d ℒ ψ f) (hZW : Z ≤ W)
    (s : (RingedSpace.TensorPower.sheaf ℒ 0).val.obj (op W)) :
    (powerDivision 𝒜 d ℒ ψ f 0).hom.val.app
        (op (Over.mk (homOfLE (hZW.trans hW))))
        ((RingedSpace.TensorPower.sheaf ℒ 0).val.map (homOfLE hZW).op s) =
      (SheafOfModules.unit Y.ringCatSheaf).val.map (homOfLE hZW).op s := by
  exact powerDivision_zero_apply 𝒜 d ℒ ψ f Z (hZW.trans hW) _

/-- Restrict `ψ(a)` and divide it by the `n`th power of `ψ(f)`. -/
def fractionValue (f : 𝒜 d) (n : ℕ) (a : 𝒜 (n * d)) :
    Γ(Y, sectionOpen 𝒜 d ℒ ψ f) :=
  (powerDivision 𝒜 d ℒ ψ f n).hom.val.app (op (Over.mk (𝟙 _)))
    ((RingedSpace.TensorPower.sheaf ℒ n).val.map
      (RingedSpace.topOpenRestriction (op (sectionOpen 𝒜 d ℒ ψ f)))
      ((ψ (DirectSum.of (GradedRing.Veronese.degree 𝒜 d) n a)) n))

/-- Evaluate a raw homogeneous fraction. `Nat.find` computes the least exponent from the
actual membership of its denominator in `powers f`; no classifier existence is used.
Projection also handles zero denominators, when the section open is empty. -/
def rawFractionValue (f : 𝒜 d)
    (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f.1)) :
    Γ(Y, sectionOpen 𝒜 d ℒ ψ f) := by
  classical
  let n := Nat.find z.den_mem
  exact fractionValue 𝒜 d ℒ ψ f n ((DirectSum.decompose 𝒜 z.num.1) (n * d))

/-- The fraction formula respects equality in the ordinary localization. -/
theorem rawFractionValue_sound
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d)
    (z w : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f.1))
    (h : HomogeneousLocalization.NumDenSameDeg.embedding 𝒜 _ z =
      HomogeneousLocalization.NumDenSameDeg.embedding 𝒜 _ w) :
    rawFractionValue 𝒜 d ℒ ψ f z = rawFractionValue 𝒜 d ℒ ψ f w := sorry

/-- The function on the degree-zero homogeneous localization, defined by quotient descent. -/
def localFunction (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d) :
    HomogeneousLocalization.Away 𝒜 f.1 → Γ(Y, sectionOpen 𝒜 d ℒ ψ f) :=
  Quotient.lift (rawFractionValue 𝒜 d ℒ ψ f)
    (rawFractionValue_sound 𝒜 d ℒ ψ hgraded f)

/-- The descended fraction formula preserves zero. -/
theorem localFunction_zero
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d) :
    localFunction 𝒜 d ℒ ψ hgraded f 0 = 0 := by
  classical
  let z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f.1) := 0
  let n := Nat.find z.den_mem
  change rawFractionValue 𝒜 d ℒ ψ f z = 0
  simp [rawFractionValue, fractionValue, z]
  change ((powerDivision 𝒜 d ℒ ψ f n).hom.val.app (op (Over.mk (𝟙 _)))).hom
    (((RingedSpace.TensorPower.sheaf ℒ n).val.map
      (RingedSpace.topOpenRestriction (op (sectionOpen 𝒜 d ℒ ψ f)))).hom 0) = 0
  rw [map_zero]
  exact map_zero ((powerDivision 𝒜 d ℒ ψ f n).hom.val.app (op (Over.mk (𝟙 _)))).hom

/-- The descended fraction formula preserves one. -/
theorem localFunction_one
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d) :
    localFunction 𝒜 d ℒ ψ hgraded f 1 = 1 := sorry

/-- The descended fraction formula preserves addition. -/
theorem localFunction_add
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d)
    (a b : HomogeneousLocalization.Away 𝒜 f.1) :
    localFunction 𝒜 d ℒ ψ hgraded f (a + b) =
      localFunction 𝒜 d ℒ ψ hgraded f a + localFunction 𝒜 d ℒ ψ hgraded f b := sorry

/-- The descended fraction formula preserves multiplication. -/
theorem localFunction_mul
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d)
    (a b : HomogeneousLocalization.Away 𝒜 f.1) :
    localFunction 𝒜 d ℒ ψ hgraded f (a * b) =
      localFunction 𝒜 d ℒ ψ hgraded f a * localFunction 𝒜 d ℒ ψ hgraded f b := sorry

/-- The actual local ring map `a/f^n ↦ ψ(a)/ψ(f)^n`. -/
def localRingHom (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d) :
    HomogeneousLocalization.Away 𝒜 f.1 →+* Γ(Y, sectionOpen 𝒜 d ℒ ψ f) where
  toFun := localFunction 𝒜 d ℒ ψ hgraded f
  map_zero' := localFunction_zero 𝒜 d ℒ ψ hgraded f
  map_one' := localFunction_one 𝒜 d ℒ ψ hgraded f
  map_add' := localFunction_add 𝒜 d ℒ ψ hgraded f
  map_mul' := localFunction_mul 𝒜 d ℒ ψ hgraded f

/-- The local ring map has the prescribed value on every homogeneous fraction. -/
theorem localRingHom_mk
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    localRingHom 𝒜 d ℒ ψ hgraded f (HomogeneousLocalization.Away.mk 𝒜 f.2 n a ha) =
      fractionValue 𝒜 d ℒ ψ f n ⟨a, by simpa [nsmul_eq_mul] using ha⟩ := sorry

/-- The morphism from the section open to the corresponding projective basic open,
followed by its inclusion into the fixed-degree open. -/
def localMorphism (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ) (f : 𝒜 d) :
    (sectionOpen 𝒜 d ℒ ψ f).toScheme ⟶ (Proj.degreeOpen 𝒜 d).toScheme :=
  (sectionOpen 𝒜 d ℒ ψ f).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (localRingHom 𝒜 d ℒ ψ hgraded f)) ≫
    (Proj.basicOpenIsoSpec 𝒜 f.1 f.2 hd).inv ≫
    (Proj 𝒜).homOfLE (Proj.basicOpen_le_degreeOpen 𝒜 f.2)

/-- Generation by the degree-one images makes their nonvanishing opens cover. -/
theorem sectionOpen_isOpenCover
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) :
    TopologicalSpace.IsOpenCover (sectionOpen 𝒜 d ℒ ψ) := by
  classical
  let s := veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ
  have hspan :=
    (SheafOfModules.GeneratingSections.CommRing.epi_iff_stalkSpan_eq_top s).mp hgen
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank 1 ℒ :=
    RingedSpace.rankOne_of_isInvertible ℒ (fun x ↦ inferInstance)
  apply top_le_iff.mp
  intro x _
  simp only [TopologicalSpace.Opens.mem_iSup]
  by_contra hx
  push_neg at hx
  have hs : ∀ f, SheafOfModules.sectionGermOfCommRing (s f) x ∈
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk x)) •
        (⊤ : Submodule (Y.presheaf.stalk x) (RingedSpace.stalkModuleCat ℒ x)) := by
    intro f
    exact not_not.mp (hx f)
  have hle : (⊤ : Submodule (Y.presheaf.stalk x) (RingedSpace.stalkModuleCat ℒ x)) ≤
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk x)) • ⊤ := by
    calc
      _ = SheafOfModules.GeneratingSections.CommRing.stalkSpan s x := (hspan x).symm
      _ ≤ _ := Submodule.span_le.mpr (Set.range_subset_iff.mpr hs)
  obtain ⟨e⟩ := RingedSpace.stalkModuleCat_freeRankOne ℒ x
  have hm := Submodule.map_mono (f := e.toLinearEquiv.toLinearMap) hle
  rw [Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk x)).ne_top
    (top_le_iff.mp (by simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hm))

/-- The cover is indexed by actual degree-one generators, with the actual open inclusions. -/
def sectionCover (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) : Y.OpenCover :=
  Y.openCoverOfIsOpenCover (sectionOpen 𝒜 d ℒ ψ)
    (sectionOpen_isOpenCover 𝒜 d ℒ ψ hgen)

/-- The two fraction maps agree on every overlap of section opens. -/
theorem localMorphism_compatible (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) (f g : 𝒜 d) :
    CategoryTheory.Limits.pullback.fst
        ((sectionCover 𝒜 d ℒ ψ hgen).f f) ((sectionCover 𝒜 d ℒ ψ hgen).f g) ≫
        localMorphism 𝒜 d ℒ ψ hd hgraded f =
      CategoryTheory.Limits.pullback.snd
        ((sectionCover 𝒜 d ℒ ψ hgen).f f) ((sectionCover 𝒜 d ℒ ψ hgen).f g) ≫
        localMorphism 𝒜 d ℒ ψ hd hgraded g := sorry

/-- The fixed-degree morphism obtained by gluing the explicit fraction maps.
It takes no target point and does not select a morphism from an existence theorem. -/
def morphism (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) :
    Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme :=
  (sectionCover 𝒜 d ℒ ψ hgen).glueMorphisms
    (localMorphism 𝒜 d ℒ ψ hd hgraded)
    (localMorphism_compatible 𝒜 d ℒ ψ hd hgraded hgen)

/-- The glued morphism restricts to the explicitly constructed local fraction morphism. -/
theorem sectionOpen_ι_morphism (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) (f : 𝒜 d) :
    (sectionOpen 𝒜 d ℒ ψ f).ι ≫ morphism 𝒜 d ℒ ψ hd hgraded hgen =
      localMorphism 𝒜 d ℒ ψ hd hgraded f :=
  (sectionCover 𝒜 d ℒ ψ hgen).ι_glueMorphisms
    (localMorphism 𝒜 d ℒ ψ hd hgraded)
    (localMorphism_compatible 𝒜 d ℒ ψ hd hgraded hgen) f

/-- The factorization specified by the glued fraction morphism. -/
def factorization (hd : 1 ≤ d)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) :
    Proj.DegreeOpenFactorization 𝒜 Y where
  degree := d
  positive := hd
  map := morphism 𝒜 d ℒ ψ hd hgraded hgen

variable (P : ProjTwistPresentation 𝒜) (hd : 1 ≤ d)
variable (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
variable (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ)

/-- The pulled-back degree twist of the constructed morphism. -/
abbrev comparisonSource : Y.Modules :=
  Proj.DegreeOpenFactorization.lineBundle 𝒜 P (factorization 𝒜 d ℒ ψ hd hgraded hgen)

/-- Pull back the actual homogeneous sections `f/1`, before any line-bundle comparison. -/
def sourceSectionFamily : 𝒜 d → (comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen).sections :=
  fun f ↦ RingedSpace.sectionFromTop _
    ((P.actualSectionMap d ≫
      Scheme.Modules.globalSectionsPullback
        ((factorization 𝒜 d ℒ ψ hd hgraded hgen).toProj 𝒜) (P.actualTwist d)).hom f)

/-- Evaluation by the pulled-back degree-d sections. -/
def sourceEvaluation :
    SheafOfModules.free (R := Y.ringCatSheaf) (𝒜 d) ⟶ comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen :=
  ((comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen).freeHomEquiv).symm
    (sourceSectionFamily 𝒜 d ℒ ψ P hd hgraded hgen)

/-- These sections generate the pulled-back twist because the morphism lands in the degree open. -/
theorem sourceEvaluation_epi : Epi (sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen) := sorry

/-- The fraction formulas imply that every relation between the pulled-back homogeneous
sections also holds between their prescribed images in the given invertible module. -/
theorem sourceEvaluation_kernel :
    CategoryTheory.Limits.kernel.ι (sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen) ≫
      (ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ) = 0 := sorry

/-- The specified coimage-to-twist map is invertible because evaluation is an epimorphism.
This names the exact canonical map inverted in the descent construction. -/
theorem sourceCoimage_isIso :
    IsIso (Abelian.factorThruCoimage (sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen)) := by
  letI := sourceEvaluation_epi 𝒜 d ℒ ψ P hd hgraded hgen
  infer_instance

/-- Descend the prescribed images by inverting the fixed coimage comparison, then applying
cokernel descent. No classifier or isomorphism is selected from an existence theorem. -/
def comparisonHom : comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen ⟶ ℒ := by
  letI := sourceCoimage_isIso 𝒜 d ℒ ψ P hd hgraded hgen
  exact @inv (RingedSpace.Modules Y.toRingedSpace) _ _ _
    (Abelian.factorThruCoimage (sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen)) inferInstance ≫
    CategoryTheory.Limits.cokernel.desc (C := RingedSpace.Modules Y.toRingedSpace) _
      ((ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ))
      (sourceEvaluation_kernel 𝒜 d ℒ ψ P hd hgraded hgen)

/-- The comparison sends each pulled-back homogeneous generator to its prescribed section. -/
theorem sourceEvaluation_comparisonHom :
    sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen ≫
      comparisonHom 𝒜 d ℒ ψ P hd hgraded hgen =
        (ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ) := by
  letI := sourceCoimage_isIso 𝒜 d ℒ ψ P hd hgraded hgen
  let E := sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen
  let D := CategoryTheory.Limits.cokernel.desc (C := RingedSpace.Modules Y.toRingedSpace) _
    ((ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ))
    (sourceEvaluation_kernel 𝒜 d ℒ ψ P hd hgraded hgen)
  change E ≫ inv (Abelian.factorThruCoimage E) ≫ D = _
  calc
    _ = (Abelian.coimage.π E ≫ Abelian.factorThruCoimage E) ≫
        inv (Abelian.factorThruCoimage E) ≫ D :=
      congrArg (fun k ↦ k ≫ inv (Abelian.factorThruCoimage E) ≫ D)
        (Abelian.coimage.fac E).symm
    _ = _ := by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      exact CategoryTheory.Limits.cokernel.π_desc _ _ _

/-- Generation and the local fraction formulas make this particular descended map invertible.
This is a named D1 obligation for the inverse of the specified comparison. -/
theorem comparisonHom_isIso : IsIso (comparisonHom 𝒜 d ℒ ψ P hd hgraded hgen) := sorry

/-- The normalized line-bundle comparison, with its forward map fixed by cokernel descent. -/
def comparisonIso : comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen ≅ ℒ :=
  @asIso _ _ _ _ (comparisonHom 𝒜 d ℒ ψ P hd hgraded hgen)
    (comparisonHom_isIso 𝒜 d ℒ ψ P hd hgraded hgen)

/-- Normalization on degree-one generators uniquely determines the forward comparison. -/
theorem comparisonHom_unique
    (β : comparisonSource 𝒜 d ℒ ψ P hd hgraded hgen ⟶ ℒ)
    (hβ : sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen ≫ β =
      (ℒ.freeHomEquiv).symm (veroneseDegreeOneSectionFamily 𝒜 d ℒ ψ)) :
    β = comparisonHom 𝒜 d ℒ ψ P hd hgraded hgen := by
  letI := sourceEvaluation_epi 𝒜 d ℒ ψ P hd hgraded hgen
  apply (cancel_epi (sourceEvaluation 𝒜 d ℒ ψ P hd hgraded hgen)).mp
  exact hβ.trans (sourceEvaluation_comparisonHom 𝒜 d ℒ ψ P hd hgraded hgen).symm

/-- The normalized comparison intertwines all homogeneous components, using a twist
comparison whose degree-one component is the canonical tensor-power identification. -/
theorem comparisonIso_compatible :
    Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P
      (factorization 𝒜 d ℒ ψ hd hgraded hgen) ℒ ψ
      (comparisonIso 𝒜 d ℒ ψ P hd hgraded hgen) := sorry

end VeroneseClassifier

/-- A raw map to a positive-degree open is twist-compatible with a graded section map when every
positive-degree witness and every explicit twist presentation gives a unique compatible
line-bundle isomorphism, using twist comparisons normalized in degree one. -/
def degreeOpenTwistCompatibility (d : ℕ) (ℒ : Y.Modules)
    [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme) : Prop :=
  ∀ (hd : 1 ≤ d) (P : ProjTwistPresentation 𝒜),
    let x : Proj.DegreeOpenFactorization 𝒜 Y :=
      { degree := d, positive := hd, map := φd }
    ∃! α : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ,
      Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ α

/-- Twist compatibility is characterized by a unique compatible isomorphism from the pulled-back
degree twist to the invertible module for every positivity witness and twist presentation,
with the comparison normalized in degree one. -/
theorem degreeOpenTwistCompatibility_iff (d : ℕ) (ℒ : Y.Modules)
    [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme) :
    degreeOpenTwistCompatibility 𝒜 d ℒ ψ φd ↔
      ∀ (hd : 1 ≤ d) (P : ProjTwistPresentation 𝒜),
      let x : Proj.DegreeOpenFactorization 𝒜 Y :=
        { degree := d, positive := hd, map := φd }
      ∃! α : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ,
        Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ α := Iff.rfl

/-- Compatibility with the canonical Serre twist on a fixed degree open.  The existential
presentation is internal: callers only see the canonical pullback module, while the proof may
instantiate the presentation API with any Serre presentation. -/
def serreSectionMapCompatible (d : ℕ) (hd : 1 ≤ d) (ℒ : Y.Modules)
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme)
    (α : (Scheme.Modules.pullback φd).obj
      ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) ≅ ℒ) : Prop :=
  ∃ P : ProjTwistPresentation 𝒜, ∃ hP : P.IsSerre,
    let x : Proj.DegreeOpenFactorization 𝒜 Y :=
      { degree := d, positive := hd, map := φd }
    let htw := ProjTwistPresentation.actualTwist_eq_serre P hP (d : ℤ)
    let β : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ :=
      (eqToIso (congrArg (fun M ↦ (Scheme.Modules.pullback (x.toProj 𝒜)).obj M) htw) ≪≫
        ((Scheme.Modules.pullbackComp φd (Proj.degreeOpen 𝒜 d).ι).app
          (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))).symm) ≪≫ α
    Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ β

/-- A grading-preserving Veronese map whose degree-one image generates an invertible module
determines a unique morphism to the corresponding degree open and, for a fixed twist
presentation, a unique compatible isomorphism from the pulled-back twist. Compatibility uses
twist comparisons normalized in degree one, so rescaling the comparison cannot compensate for
rescaling the line-bundle isomorphism. -/
theorem existsUnique_degreeOpenMorphismAndTwistIso_of_veroneseSectionMap
    (P : ProjTwistPresentation 𝒜) (d : ℕ) (hd : 1 ≤ d)
    (ℒ : Y.Modules) [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) :
    ∃! φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme,
      let x : Proj.DegreeOpenFactorization 𝒜 Y :=
        { degree := d, positive := hd, map := φd }
      ∃! α : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ,
        Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ α := sorry

/-- Serre compatibility can be checked in any supplied Serre presentation. The comparison
depends only on the actual twist algebra and its canonical homogeneous sections. -/
theorem serreSectionMapCompatible_iff (P : ProjTwistPresentation 𝒜) (hP : P.IsSerre)
    (d : ℕ) (hd : 1 ≤ d) (ℒ : Y.Modules)
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme)
    (α : (Scheme.Modules.pullback φd).obj
      ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
        (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) ≅ ℒ) :
    serreSectionMapCompatible 𝒜 d hd ℒ ψ φd α ↔
      let x : Proj.DegreeOpenFactorization 𝒜 Y :=
        { degree := d, positive := hd, map := φd }
      let htw := P.actualTwist_eq_serre hP (d : ℤ)
      Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ
        ((eqToIso (congrArg (fun M ↦ (Scheme.Modules.pullback (x.toProj 𝒜)).obj M) htw) ≪≫
          ((Scheme.Modules.pullbackComp φd (Proj.degreeOpen 𝒜 d).ι).app
            (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))).symm) ≪≫ α) := by
  constructor
  · rintro ⟨Q, hQ, hcompat⟩
    -- Transport the full algebra (including its unit and product), then the sections.
    have halg : P.twistAlgebra.algebra = Q.twistAlgebra.algebra := hP.1.trans hQ.1.symm
    have hsections : ∀ n, HEq (P.actualSectionMap n) (Q.actualSectionMap n) :=
      fun n ↦ (hP.2 n).trans (hQ.2 n).symm
    cases P with
    | mk P =>
      cases Q with
      | mk Q =>
        cases P with
        | mk algP qcP zP zoP sP aeP seP soP szP smP slP paP pdP pcP =>
          cases Q with
          | mk algQ qcQ zQ zoQ sQ aeQ seQ soQ szQ smQ slQ paQ pdQ pcQ =>
            dsimp only [ProjTwistPresentation.actualSectionMap,
              ProjTwistAlgebra.actualSectionMap] at hsections
            change algP = algQ at halg
            cases halg
            have hs : sP = sQ := funext fun n ↦ eq_of_heq (hsections n)
            cases hs
            rcases hcompat with ⟨comparison, h1, hdeg⟩
            exact ⟨{ iso := comparison.iso
                     map_one := comparison.map_one
                     map_mul := comparison.map_mul }, h1, hdeg⟩
  · intro hcompat
    exact ⟨P, hP, hcompat⟩

/-- A grading-preserving Veronese map whose degree-one image generates an invertible module
determines a unique morphism to the degree open and a unique compatible isomorphism from the
canonical Serre pullback twist. No presentation is an input; a Serre presentation is used only
inside this proposition's proof. -/
theorem existsUnique_serreDegreeOpenMorphismAndTwistIso_of_veroneseSectionMap
    (d : ℕ) (hd : 1 ≤ d)
    (ℒ : Y.Modules) [Scheme.Modules.Invertible ℒ]
    (ψ : GradedRing.Veronese 𝒜 d →+* RingedSpace.GradedSections.ring ℒ)
    (hgraded : veroneseSectionMapPreservesDegree 𝒜 d ℒ ψ)
    (hgen : veroneseDegreeOneImageGenerates 𝒜 d ℒ ψ) :
    ∃! φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme,
      ∃! α : (Scheme.Modules.pullback φd).obj
          ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
            (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) ≅ ℒ,
        serreSectionMapCompatible 𝒜 d hd ℒ ψ φd α := by
  obtain ⟨P, hP⟩ := ProjTwistPresentation.exists_serrePresentation 𝒜
  have hiff (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme) :
      (let x : Proj.DegreeOpenFactorization 𝒜 Y :=
        { degree := d, positive := hd, map := φd }
      ∃! β : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ,
        Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ β) ↔
      ∃! α : (Scheme.Modules.pullback φd).obj
          ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
            (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) ≅ ℒ,
        serreSectionMapCompatible 𝒜 d hd ℒ ψ φd α := by
    let x : Proj.DegreeOpenFactorization 𝒜 Y :=
      { degree := d, positive := hd, map := φd }
    let e : Proj.DegreeOpenFactorization.lineBundle 𝒜 P x ≅
        (Scheme.Modules.pullback φd).obj
          ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
            (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) :=
      eqToIso (congrArg (fun M ↦ (Scheme.Modules.pullback (x.toProj 𝒜)).obj M)
          (P.actualTwist_eq_serre hP (d : ℤ))) ≪≫
        ((Scheme.Modules.pullbackComp φd (Proj.degreeOpen 𝒜 d).ι).app
          (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))).symm
    have hcompat (α : (Scheme.Modules.pullback φd).obj
        ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
          (Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing 𝒜 (d : ℤ))) ≅ ℒ) :
        serreSectionMapCompatible 𝒜 d hd ℒ ψ φd α ↔
          Proj.DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ (e ≪≫ α) :=
      serreSectionMapCompatible_iff 𝒜 P hP d hd ℒ ψ φd α
    constructor
    · rintro ⟨β, hβ, hβunique⟩
      refine ⟨e.symm ≪≫ β, (hcompat _).mpr ?_, ?_⟩
      · simpa only [Iso.self_symm_id_assoc] using hβ
      · intro α hα
        have h := hβunique (e ≪≫ α) ((hcompat α).mp hα)
        simpa only [Iso.symm_self_id_assoc] using congrArg (fun γ ↦ e.symm ≪≫ γ) h
    · rintro ⟨α, hα, hαunique⟩
      refine ⟨e ≪≫ α, (hcompat α).mp hα, ?_⟩
      intro β hβ
      have hβ' : serreSectionMapCompatible 𝒜 d hd ℒ ψ φd (e.symm ≪≫ β) :=
        (hcompat _).mpr (by simpa only [Iso.self_symm_id_assoc] using hβ)
      have h := hαunique _ hβ'
      simpa only [Iso.self_symm_id_assoc] using congrArg (fun γ ↦ e ≪≫ γ) h
  obtain ⟨φd, hφd, hφdunique⟩ :=
    existsUnique_degreeOpenMorphismAndTwistIso_of_veroneseSectionMap 𝒜 P d hd ℒ ψ hgraded hgen
  refine ⟨φd, (hiff φd).mp hφd, ?_⟩
  intro φd' hφd'
  exact hφdunique φd' ((hiff φd').mpr hφd')

end AlgebraicGeometry
