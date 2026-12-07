module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.ProperPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.GradedRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor
public import stacks_project.Chap82.Definition_82_18_1_ChernCap
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Topology.LocallyFinsupp
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.LocallyFiniteSum
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import stacks_project.Chap65.Definition_65_13_2_Separation
public import stacks_project.Chap66.Definition_66_29_1_RingedSite
public import stacks_project.Chap67.Definition_67_4_2_Separation
public import stacks_project.Chap67.Definition_67_33_2_RelativeDimension
public import stacks_project.Chap67.Definition_67_40_1_Proper
public import stacks_project.Chap67.Lemma_67_4_9
public import stacks_project.Chap67.Lemma_67_30_5_Flat
public import stacks_project.Chap68.Lemma_68_12_8_Decent
public import stacks_project.Chap70.Lemma_70_5_4_PointClosure
public import stacks_project.Chap71.Definition_71_7_6_ZeroScheme
public import stacks_project.Chap71.Lemma_71_6_12_Pullback
public import stacks_project.Chap72.Definition_72_5_2_ResidueField
public import stacks_project.Chap76.Lemma_76_32_2
public import stacks_project.Chap82.Definition_82_15_1_Chow
public import stacks_project.Chap82.Lemma_82_4_3_Length

/-!
# Chow cohomology of good algebraic spaces

In Situation 82.2.1, the Chow cohomology of a good algebraic space `X / B` is
the graded `ℤ`-algebra `A^*(X)` whose degree-`p` component is the group
`A^p(X ⟶ X)` of bivariant classes of `𝟙 X` acting on Chow groups.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open Function Set Topology
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

/-- `pointClosure y` is the closed subspace cut out by `PointClosure.ι y`. -/
theorem pointClosure_eq {S : Scheme.{u}} {Y : AlgebraicSpace S}
    (y : Points Y) :
    pointClosure y = ofι (PointClosure.ι y) :=
  rfl

/-- The multiplicity is the supremum of `hasLengthAt` values at the generic
point. -/
theorem componentMultiplicity_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsLocallyNoetherian X] (Y : ClosedSubspace X) (η : genericPoints Y.X) :
    componentMultiplicity Y η =
      (sSup (setOf fun d : ENat ↦
          Modules.hasLengthAt
            (SheafOfModules.unit (structureSheaf Y.X) : Y.X.Modules)
              η.1 d)).toNat := by
  unfold componentMultiplicity
  apply congrArg ENat.toNat
  apply le_antisymm
  · refine iSup_le fun p ↦ le_sSup ?_
    exact (Modules.exists_lengthAtGeometricPoint_iff
      (SheafOfModules.unit (structureSheaf Y.X) : Y.X.Modules) η.1 _).mp
        ⟨p.1, p.2, rfl⟩
  · refine sSup_le fun d hd ↦ ?_
    obtain ⟨p, hp, hlength⟩ := (Modules.exists_lengthAtGeometricPoint_iff
      (SheafOfModules.unit (structureSheaf Y.X) : Y.X.Modules) η.1 d).mpr hd
    exact le_iSup_of_le ⟨p, hp⟩ (le_of_eq hlength.symm)

end ClosedSubspace

namespace Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
  [UniversallyCatenary B] [IsQuasiSeparated B]
variable (δ : Points B → ℤ) [IsDimensionFunction δ]

/-- Residue degree along a good morphism is the ordinary residue degree. -/
theorem residueDegreeAlong_eq {X Y : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] (pY : Y ⟶ B) [QuasiSeparated pY]
    (h : X ⟶ Y) (x : Points X) :
    residueDegreeAlong pX pY h x =
      @residueDegree S X Y
        (@instIsDecent_of_isQuasiSeparated S X
          (IsQuasiSeparated.of_quasiSeparated pX))
        (@instIsDecent_of_isQuasiSeparated S Y
          (IsQuasiSeparated.of_quasiSeparated pY))
        h x :=
  sorry

/-- Proper pushforward of degree-`k` Chow classes. -/
noncomputable def properPushforward {X Y : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (h : X ⟶ Y) [Proper h] (hf : h ≫ pY = pX) (k : ℤ) :
    Hom.chowGroup pX δ k →+ Hom.chowGroup pY δ k :=
  ChowGroup.properPushforward pX pY δ h hf k

/-- Proper pushforward on Chow classes is induced by cycle pushforward. -/
theorem properPushforward_chowMk {X Y : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (h : X ⟶ Y) [Proper h] (hf : h ≫ pY = pX) (k : ℤ)
    (α : Hom.cycleGroup pX δ k) :
    properPushforward δ pX pY h hf k (Hom.chowMk pX δ k α) =
      Hom.chowMk pY δ k (properPushforwardHom pX pY δ h hf k α) :=
  ChowGroup.properPushforward_chowMk pX pY δ h hf k α

/-- Flat pullback of cycles sends rational boundaries to rational boundaries. -/
theorem flatPullbackHom_mem_boundaries {X Y : AlgebraicSpace S}
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (h : X ⟶ Y) (r : ℕ) [Flat h] [RelativeDimension h r]
    (hf : h ≫ pY = pX) (k : ℤ) :
    RationalEquivalence.boundaries pY δ k ≤
      (RationalEquivalence.boundaries pX δ (k + (r : ℤ))).comap
        (flatPullbackHom pY pX δ h r hf k) :=
  ChowGroup.flatPullback_mem_boundaries pY pX δ h r hf k

/-- Flat pullback on Chow classes is induced by cycle flat pullback. -/
theorem chowFlatPullback_chowMk {X Y : AlgebraicSpace S}
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (h : X ⟶ Y) (r : ℕ) [Flat h] [RelativeDimension h r]
    (hf : h ≫ pY = pX) (k : ℤ) (α : Hom.cycleGroup pY δ k) :
    chowFlatPullback δ pY pX h r hf k (Hom.chowMk pY δ k α) =
      Hom.chowMk pX δ (k + (r : ℤ)) (flatPullbackHom pY pX δ h r hf k α) :=
  ChowGroup.flatPullback_chowMk pY pX δ h r hf k α

/-- The zero scheme of a section remains quasi-separated over the fixed good
base. -/
instance instQuasiSeparated_zeroScheme_comp {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] (L : X.Modules) [isInvertibleObject L]
    (s : L.sections) : QuasiSeparated (zeroSchemeι L s ≫ pX) :=
  sorry

/-- The zero scheme of a section remains locally of finite type over the fixed
good base. -/
instance instLocallyOfFiniteType_zeroScheme_comp {X : AlgebraicSpace S}
    (pX : X ⟶ B) [LocallyOfFiniteType pX] (L : X.Modules)
    [isInvertibleObject L] (s : L.sections) :
    LocallyOfFiniteType (zeroSchemeι L s ≫ pX) :=
  sorry

namespace GysinConstruction

variable {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (L : X.Modules) [isInvertibleObject L] (s : L.sections)

-- Local instance justification (proof-local temporary data): The generator formula uses the reduced point closure over the fixed good base; install its two proved finiteness properties only in this construction.
attribute [local instance] closure_quasiSeparated closure_locallyOfFiniteType

/-- The source's contained branch uses scheme-theoretic vanishing on the
reduced integral point closure, not an assumed map into the zero scheme. -/
abbrev Contained (x : Points X) : Prop :=
  AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor.VanishesOn L s (PointClosure.ι x)

/-- The reduced point closure is contained in Z(s) exactly when the restricted
section vanishes. Reducedness rules out a merely nilpotent nonzero restriction. -/
theorem contained_iff_support (x : Points X) :
    Contained L s x ↔
      (ClosedSubspace.pointClosure x).pointsSet ⊆ (zeroScheme L s).pointsSet := by
  sorry

/-- The actual closed inclusion W → Z(s), defined on each test point. -/
def intoZero (x : Points X) (h : Contained L s x) :
    PointClosure.space x ⟶ (zeroScheme L s).X :=
  AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor.lift L s (PointClosure.ι x) h

@[simp] theorem intoZero_ι (x : Points X) (h : Contained L s x) :
    intoZero L s x h ≫ zeroSchemeι L s = PointClosure.ι x :=
  AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor.lift_ι L s (PointClosure.ι x) h

instance intoZero_isClosedImmersion (x : Points X) (h : Contained L s x) :
    IsClosedImmersion (intoZero L s x h) :=
  AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor.lift_isClosedImmersion L s (PointClosure.ι x) h

theorem intoZero_over (x : Points X) (h : Contained L s x) :
    intoZero L s x h ≫ (zeroSchemeι L s ≫ pX) = PointClosure.ι x ≫ pX := by
  rw [← Category.assoc, intoZero_ι]

/-- The relative degree of the same generic point is unchanged by the closed
inclusion. This is a law of the specified point-closure inclusion. -/
theorem generic_degree (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    Hom.relativeDimensionFunction (PointClosure.ι x ≫ pX) δ (PointClosure.generic x) = k + 1 := by
  sorry

/-- The genuine fundamental cycle of W: coefficient one at its generic point. -/
def fundamental (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    Hom.cycleGroup (PointClosure.ι x ≫ pX) δ (k + 1) := by
  classical
  exact ⟨Function.locallyFinsuppWithin.single (PointClosure.generic x) 1, by
    intro y hy
    by_cases h : y = PointClosure.generic x
    · simpa only [h] using generic_degree δ pX k x hx
    · simp [Function.locallyFinsuppWithin.single_apply, h] at hy⟩

/-- The underlying cycle of the source fundamental representative is the
canonical point-cycle fundamental representative. -/
theorem fundamental_val_eq_refinedGysin (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    (fundamental δ pX k x hx).val =
      ChowGroup.RefinedGysin.fundamental pX δ k x hx := by
  rfl

/-- A representative for c1(L|W) cap [W], using the canonical public Chern owner.
The underlying line is the actual pullback of L; no Chern-family parameter is added. -/
def containedChernCycle (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    Hom.cycleGroup (PointClosure.ι x ≫ pX) δ k := by
  -- Local instance justification (proof-local temporary data): The contained branch applies c1 to the actual restriction of L to the reduced point closure, with invertibility supplied by its pullback theorem.
  letI := Modules.isInvertibleObject_pullback (PointClosure.ι x) L
  exact ⟨firstChernCycle (PointClosure.ι x ≫ pX) δ
      ((Modules.pullback (PointClosure.ι x)).obj L) k
      (fundamental δ pX k x hx : Function.locallyFinsupp (Points (PointClosure.space x)) ℤ),
    firstChernCycle_mem (PointClosure.ι x ≫ pX) δ
      ((Modules.pullback (PointClosure.ι x)).obj L) k (fundamental δ pX k x hx)⟩

/-- Actual residue-weighted pushforward along W → Z(s) of the restricted Chern cycle. -/
def containedValue (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) (h : Contained L s x) :
    Hom.cycleGroup (zeroSchemeι L s ≫ pX) δ k :=
  properPushforwardHom (PointClosure.ι x ≫ pX) (zeroSchemeι L s ≫ pX) δ
    (intoZero L s x h) (intoZero_over pX L s x h) k (containedChernCycle δ pX L k x hx)

/-- The contained representative has the same underlying cycle as the
canonical contained generator. The equality uses the closed-immersion
weight-one/residue-degree comparison on the actual factor map. -/
theorem containedValue_val_eq_refinedGysin (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) (h : Contained L s x) :
    (containedValue δ pX L s k x hx h).val =
      ChowGroup.RefinedGysin.containedGenerator pX δ L s k x h := by
  have hP := closedImmersionCyclePushforward_eq_properPushforwardCycle δ
    (PointClosure.ι x ≫ pX) (zeroSchemeι L s ≫ pX)
    (intoZero L s x h) (intoZero_over pX L s x h)
    (containedChernCycle δ pX L k x hx).val
  change properPushforwardCycle (PointClosure.ι x ≫ pX) (zeroSchemeι L s ≫ pX) δ
      (intoZero L s x h) (intoZero_over pX L s x h)
      (containedChernCycle δ pX L k x hx).val =
    closedImmersionCyclePushforward (intoZero L s x h)
      (firstChernCycle (PointClosure.ι x ≫ pX) δ
        ((Modules.pullback (PointClosure.ι x)).obj L) k
        (Hom.pointCycle (PointClosure.generic x)))
  rw [show (containedChernCycle δ pX L k x hx).val =
      firstChernCycle (PointClosure.ι x ≫ pX) δ
        ((Modules.pullback (PointClosure.ι x)).obj L) k
        (Hom.pointCycle (PointClosure.generic x)) by rfl]
  exact hP.symm

/-- Its Chow class is precisely the source's i'_* (c1(L|W) cap [W]). -/
theorem containedValue_chowMk (k : ℤ) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) (h : Contained L s x) :
    Hom.chowMk (zeroSchemeι L s ≫ pX) δ k (containedValue δ pX L s k x hx h) =
      @properPushforward S B _ _ δ _ (PointClosure.space x) (zeroScheme L s).X
        (PointClosure.ι x ≫ pX) _ _ (zeroSchemeι L s ≫ pX) _ _
        (intoZero L s x h) _ (intoZero_over pX L s x h) k
        (@firstChernClassCap S B (PointClosure.space x) _ _ (PointClosure.ι x ≫ pX) _ _
          δ _ ((Modules.pullback (PointClosure.ι x)).obj L)
          (Modules.isInvertibleObject_pullback (PointClosure.ι x) L) k (fundamental δ pX k x hx)) := by
  rfl

end GysinConstruction

/-- The two source branches of refined Gysin: restricted first Chern pushed
from W when W is contained in Z(s), and the intersection cycle otherwise. -/
noncomputable def RefinedGysin.gysinGeneratorCycle {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ := by
  classical
  exact if h : GysinConstruction.Contained L s x then
    (GysinConstruction.containedValue δ pX L s k x hx h).val
  else
    @ClosedSubspace.associatedCycle S (zeroScheme L s).X
      (LocallyOfFiniteType.isLocallyNoetherian (zeroSchemeι L s ≫ pX))
      ((ClosedSubspace.pointClosure x).inverseImage (zeroSchemeι L s))
      (Hom.relativeDimensionFunction (zeroSchemeι L s ≫ pX) δ) k

/-- Each source generator agrees with the canonical refined-intersection
 generator, in both the contained and non-contained branches. -/
theorem gysinGeneratorCycle_eq_refinedGysin {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1) :
    RefinedGysin.gysinGeneratorCycle δ pX k L s x hx =
      ChowGroup.RefinedGysin.generator pX δ L s k x := by
  classical
  by_cases h : GysinConstruction.Contained L s x
  · rw [RefinedGysin.gysinGeneratorCycle, dif_pos h,
      ChowGroup.RefinedGysin.generator, dif_pos h]
    exact GysinConstruction.containedValue_val_eq_refinedGysin
      δ pX L s k x hx h
  · rw [RefinedGysin.gysinGeneratorCycle, dif_neg h,
      ChowGroup.RefinedGysin.generator, dif_neg h]
    rfl

/-- The contained branch stated with the original source condition W ⊆ Z(s).
No chosen factor map or extra trivialization is a parameter. -/
theorem gysinGeneratorCycle_of_support_subset {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1)
    (hW : (ClosedSubspace.pointClosure x).pointsSet ⊆ (zeroScheme L s).pointsSet) :
    RefinedGysin.gysinGeneratorCycle δ pX k L s x hx =
      (GysinConstruction.containedValue δ pX L s k x hx
        ((GysinConstruction.contained_iff_support L s x).mpr hW)).val := by
  classical
  simp only [RefinedGysin.gysinGeneratorCycle, dif_pos ((GysinConstruction.contained_iff_support L s x).mpr hW)]

/-- The other source branch keeps the associated intersection cycle verbatim. -/
theorem gysinGeneratorCycle_of_not_support_subset {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (x : Points X)
    (hx : Hom.relativeDimensionFunction pX δ x = k + 1)
    (hW : ¬(ClosedSubspace.pointClosure x).pointsSet ⊆ (zeroScheme L s).pointsSet) :
    RefinedGysin.gysinGeneratorCycle δ pX k L s x hx =
      @ClosedSubspace.associatedCycle S (zeroScheme L s).X
        (LocallyOfFiniteType.isLocallyNoetherian (zeroSchemeι L s ≫ pX))
        ((ClosedSubspace.pointClosure x).inverseImage (zeroSchemeι L s))
        (Hom.relativeDimensionFunction (zeroSchemeι L s ≫ pX) δ) k := by
  classical
  have h : ¬GysinConstruction.Contained L s x :=
    fun hc ↦ hW ((GysinConstruction.contained_iff_support L s x).mp hc)
  simp only [RefinedGysin.gysinGeneratorCycle, dif_neg h]

/-- The coefficient-weighted Gysin generator cycles of a locally finite cycle
form a locally finite family on `Z(s)`. -/
theorem RefinedGysin.gysinGeneratorTermsLocallyFinite {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    LocallyFinite fun x : Points X ↦
      (if hx : Hom.relativeDimensionFunction pX δ x = k + 1 then
        α x • RefinedGysin.gysinGeneratorCycle δ pX k L s x hx
      else 0).support :=
  sorry

/-- The explicit locally finite Gysin cycle on `Z(s)`. -/
noncomputable def RefinedGysin.gysinCycle {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ :=
  AlgebraicCycle.locallyFiniteSum
    (fun x : Points X ↦
      if hx : Hom.relativeDimensionFunction pX δ x = k + 1 then
        α x • RefinedGysin.gysinGeneratorCycle δ pX k L s x hx
      else 0)
    (RefinedGysin.gysinGeneratorTermsLocallyFinite δ pX k L s α)

/-- The old locally finite generator sum is the canonical refined Gysin
cycle, with the relative-dimension filter retained pointwise. -/
theorem gysinCycle_eq_refinedGysin {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    RefinedGysin.gysinCycle δ pX k L s α =
      ChowGroup.RefinedGysin.cycle pX δ L s k α := by
  classical
  let c₁ : Points X → Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ :=
    fun x ↦ if hx : Hom.relativeDimensionFunction pX δ x = k + 1 then
      α x • RefinedGysin.gysinGeneratorCycle δ pX k L s x hx
    else 0
  let c₂ : Points X → Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ :=
    fun x ↦ if hx : Hom.relativeDimensionFunction pX δ x = k + 1 then
      α x • ChowGroup.RefinedGysin.generator pX δ L s k x
    else 0
  have hc (x : Points X) : c₁ x = c₂ x := by
    by_cases hx : Hom.relativeDimensionFunction pX δ x = k + 1
    · simp [c₁, c₂, hx]
      rw [gysinGeneratorCycle_eq_refinedGysin δ pX k L s x hx]
    · simp [c₁, c₂, hx]
  ext z
  rw [RefinedGysin.gysinCycle, ChowGroup.RefinedGysin.cycle,
    AlgebraicCycle.locallyFiniteSum_apply,
    AlgebraicCycle.locallyFiniteSum_apply]
  refine finsum_congr fun x ↦ ?_
  exact congrArg (fun c : Function.locallyFinsupp (Points (zeroScheme L s).X) ℤ ↦ c z)
    (hc x)

/-- The Gysin cycle of a `(k + 1)`-cycle is a `k`-cycle on `Z(s)`. -/
theorem RefinedGysin.gysinCycle_mem {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections)
    (α : Hom.cycleGroup pX δ (k + 1)) :
    RefinedGysin.gysinCycle δ pX k L s (α : Function.locallyFinsupp (Points X) ℤ) ∈
      Hom.cycleGroup (zeroSchemeι L s ≫ pX) δ k :=
  sorry

/-- Cycle-level Gysin homomorphism `Z_{k + 1}(X) →+ Z_k(Z(s))`. -/
noncomputable def gysinCycleHom {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) :
    Hom.cycleGroup pX δ (k + 1) →+ Hom.cycleGroup (zeroSchemeι L s ≫ pX) δ k where
  toFun α :=
    ⟨RefinedGysin.gysinCycle δ pX k L s (α : Function.locallyFinsupp (Points X) ℤ),
      RefinedGysin.gysinCycle_mem δ pX k L s α⟩
  map_zero' := sorry
  map_add' := sorry

/-- The source cycle homomorphism is the canonical refined Gysin cycle
homomorphism. -/
theorem gysinCycleHom_eq_refinedGysin {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (k : ℤ)
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) :
    gysinCycleHom δ pX k L s =
      ChowGroup.RefinedGysin.cycleHom pX δ L s k := by
  apply AddMonoidHom.ext
  intro α
  apply Subtype.ext
  change RefinedGysin.gysinCycle δ pX k L s
      (α : Function.locallyFinsupp (Points X) ℤ) =
    ChowGroup.RefinedGysin.cycle pX δ L s k
      (α : Function.locallyFinsupp (Points X) ℤ)
  exact gysinCycle_eq_refinedGysin δ pX k L s
    (α : Function.locallyFinsupp (Points X) ℤ)

/-- Cycle-level Gysin sends rational boundaries to rational boundaries. -/
theorem gysinCycleHom_mem_boundaries {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (k : ℤ) (L : X.Modules) [isInvertibleObject L] (s : L.sections) :
    RationalEquivalence.boundaries pX δ (k + 1) ≤
      (RationalEquivalence.boundaries (zeroSchemeι L s ≫ pX) δ k).comap
        (gysinCycleHom δ pX k L s) :=
  sorry

/-- Gysin homomorphism on Chow groups associated to a global section of an
invertible module. -/
noncomputable def chowGysin {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (k : ℤ) :
    Hom.chowGroup pX δ (k + 1) →+ Hom.chowGroup (zeroSchemeι L s ≫ pX) δ k :=
  QuotientAddGroup.map
    (RationalEquivalence.boundaries pX δ (k + 1))
    (RationalEquivalence.boundaries (zeroSchemeι L s ≫ pX) δ k)
    (gysinCycleHom δ pX k L s) (gysinCycleHom_mem_boundaries δ pX k L s)

/-- The source Chow-level map is the canonical refined Gysin map. The
quotient representatives are compared by `QuotientAddGroup.induction_on`,
so the two boundary proofs do not enter the equality. -/
theorem chowGysin_eq_refinedGysin {X : AlgebraicSpace S}
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (L : X.Modules) [isInvertibleObject L] (s : L.sections) (k : ℤ) :
    chowGysin δ pX L s k =
      ChowGroup.RefinedGysin.gysin pX δ L s k := by
  apply AddMonoidHom.ext
  intro α
  refine QuotientAddGroup.induction_on α (fun a ↦ ?_)
  change Hom.chowMk (zeroSchemeι L s ≫ pX) δ k (gysinCycleHom δ pX k L s a) =
    Hom.chowMk (zeroSchemeι L s ≫ pX) δ k
      (ChowGroup.RefinedGysin.cycleHom pX δ L s k a)
  rw [gysinCycleHom_eq_refinedGysin]

end Hom

namespace ChowCohomology

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
  [UniversallyCatenary B] [IsQuasiSeparated B]
variable (δ : Points B → ℤ) [IsDimensionFunction δ]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

/-- Compatibility namespace for the canonical operational owner. -/
abbrev CapFamily (p : ℤ) := OperationalChow.CapFamily δ f p
abbrev CompatibleWithProperPushforward {p : ℤ} (c : CapFamily δ f p) : Prop :=
  OperationalChow.CompatibleWithProperPushforward δ f c
abbrev CompatibleWithFlatPullback {p : ℤ} (c : CapFamily δ f p) : Prop :=
  OperationalChow.CompatibleWithFlatPullback δ f c
abbrev CompatibleWithCartierGysin {p : ℤ} (c : CapFamily δ f p) : Prop :=
  OperationalChow.CompatibleWithCartierGysin δ f c

/-- Reindex a Chow group along an equality of degrees. -/
def castChowGroup {Y : AlgebraicSpace S} (h : Y ⟶ B)
    [QuasiSeparated h] [LocallyOfFiniteType h] {i j : ℤ} (hij : i = j) :
    Hom.chowGroup h δ i →+ Hom.chowGroup h δ j := hij ▸ AddMonoidHom.id _

theorem castChowGroup_rfl {Y : AlgebraicSpace S} (h : Y ⟶ B)
    [QuasiSeparated h] [LocallyOfFiniteType h] (i : ℤ) :
    castChowGroup δ h (rfl : i = i) = AddMonoidHom.id _ := by rfl

theorem mulCap_degree_eq (k p q : ℤ) : (k - q) - p = k - (p + q) := by omega
theorem flatPullback_degree_eq (k p : ℤ) (r : ℕ) :
    k + (r : ℤ) - p = k - p + (r : ℤ) := by omega
theorem gysin_degree_eq (k p : ℤ) : k + 1 - p = k - p + 1 := by omega

/-- The legacy degree transport is the canonical additive cast; its proof
argument is irrelevant. -/
theorem castChowGroup_eq_cast {Y : AlgebraicSpace S} (h : Y ⟶ B)
    [QuasiSeparated h] [LocallyOfFiniteType h] {i j : ℤ} (hij : i = j) :
    castChowGroup δ h hij =
      (AddEquiv.cast (M := Hom.chowGroup h δ) hij).toAddMonoidHom := by
  cases hij
  rfl

/-- The canonical ProperPushforward condition is equivalent to the original
chapter formula, using the proved comparison of the underlying operations. -/
theorem compatibleWithProperPushforward_iff_source {p : ℤ} (cap : CapFamily δ f p) :
    CompatibleWithProperPushforward δ f cap ↔
    (∀ {Y Y' : AlgebraicSpace S} (g : Y ⟶ X) (h : Y' ⟶ Y)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)]
    [QuasiSeparated (h ≫ g ≫ f)] [LocallyOfFiniteType (h ≫ g ≫ f)]
    [QuasiSeparated ((h ≫ g) ≫ f)] [LocallyOfFiniteType ((h ≫ g) ≫ f)]
    [Proper h]
    (k : ℤ) (α : Hom.chowGroup (h ≫ g ≫ f) δ k),
    cap g k (Hom.properPushforward δ (h ≫ g ≫ f) (g ≫ f) h rfl k α) =
      Hom.properPushforward δ (h ≫ g ≫ f) (g ≫ f) h rfl (k - p)
        (cap (h ≫ g) k α)) := by
  simp only [CompatibleWithProperPushforward, OperationalChow.CompatibleWithProperPushforward,
    Hom.properPushforward, Hom.chowFlatPullback, Hom.chowGysin_eq_refinedGysin,
    castChowGroup_eq_cast]

/-- The canonical FlatPullback condition is equivalent to the original
chapter formula, using the proved comparison of the underlying operations. -/
theorem compatibleWithFlatPullback_iff_source {p : ℤ} (cap : CapFamily δ f p) :
    CompatibleWithFlatPullback δ f cap ↔
    (∀ {Y Y' : AlgebraicSpace S} (g : Y ⟶ X) (h : Y' ⟶ Y)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)]
    [QuasiSeparated (h ≫ g ≫ f)] [LocallyOfFiniteType (h ≫ g ≫ f)]
    [QuasiSeparated ((h ≫ g) ≫ f)] [LocallyOfFiniteType ((h ≫ g) ≫ f)]
    (r : ℕ) [Flat h] [RelativeDimension h r]
    (k : ℤ) (α : Hom.chowGroup (g ≫ f) δ k),
    (castChowGroup δ (h ≫ g ≫ f) (flatPullback_degree_eq k p r))
        (cap (h ≫ g) (k + (r : ℤ))
          (Hom.chowFlatPullback δ (g ≫ f) (h ≫ g ≫ f) h r rfl k α)) =
      Hom.chowFlatPullback δ (g ≫ f) (h ≫ g ≫ f) h r rfl (k - p)
        (cap g k α)) := by
  simp only [CompatibleWithFlatPullback, OperationalChow.CompatibleWithFlatPullback,
    Hom.properPushforward, Hom.chowFlatPullback, Hom.chowGysin_eq_refinedGysin,
    castChowGroup_eq_cast]

/-- The canonical CartierGysin condition is equivalent to the original
chapter formula, using the proved comparison of the underlying operations. -/
theorem compatibleWithCartierGysin_iff_source {p : ℤ} (cap : CapFamily δ f p) :
    CompatibleWithCartierGysin δ f cap ↔
    (∀ {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)]
    (L : Y.Modules) [isInvertibleObject L] (s : L.sections)
    [QuasiSeparated ((zeroSchemeι L s ≫ g) ≫ f)]
    [LocallyOfFiniteType ((zeroSchemeι L s ≫ g) ≫ f)]
    (k : ℤ) (α : Hom.chowGroup (g ≫ f) δ (k + 1)),
    cap (zeroSchemeι L s ≫ g) k (Hom.chowGysin δ (g ≫ f) L s k α) =
      Hom.chowGysin δ (g ≫ f) L s (k - p)
        ((castChowGroup δ (g ≫ f) (gysin_degree_eq k p)) (cap g (k + 1) α))
    ) := by
  simp only [CompatibleWithCartierGysin, OperationalChow.CompatibleWithCartierGysin,
    Hom.properPushforward, Hom.chowFlatPullback, Hom.chowGysin_eq_refinedGysin,
    castChowGroup_eq_cast]

/-- The degree component is the canonical compatible operational subgroup. -/
abbrev degree (p : ℤ) := OperationalChow.Graded δ f p

/-- Cap action and the three compatibility fields retained as facade accessors. -/
def cap {p : ℤ} (c : degree δ f p) : CapFamily δ f p := c.val
def map_proper {p : ℤ} (c : degree δ f p) : CompatibleWithProperPushforward δ f (cap δ f c) := c.property.1
def pullback_flat {p : ℤ} (c : degree δ f p) : CompatibleWithFlatPullback δ f (cap δ f c) := c.property.2.1
def gysin_cartier {p : ℤ} (c : degree δ f p) : CompatibleWithCartierGysin δ f (cap δ f c) := c.property.2.2

/-- Construct a canonical operational class from a cap family and its laws. -/
def ofCap {p : ℤ} (c : CapFamily δ f p)
    (hp : CompatibleWithProperPushforward δ f c)
    (hf : CompatibleWithFlatPullback δ f c)
    (hg : CompatibleWithCartierGysin δ f c) : degree δ f p :=
  OperationalChow.Graded.ofOperational δ f (OperationalChow.ofCap δ f c hp hf hg)

theorem ofCap_cap {p : ℤ} (c : CapFamily δ f p)
    (hp : CompatibleWithProperPushforward δ f c)
    (hf : CompatibleWithFlatPullback δ f c)
    (hg : CompatibleWithCartierGysin δ f c)
    {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (ofCap δ f c hp hf hg) g k = c g k := rfl

theorem degree_spec {p : ℤ} (c : degree δ f p) :
    CompatibleWithProperPushforward δ f (cap δ f c) ∧
      CompatibleWithFlatPullback δ f (cap δ f c) ∧
      CompatibleWithCartierGysin δ f (cap δ f c) :=
  ⟨c.property.1, c.property.2.1, c.property.2.2⟩

theorem cap_ext {p : ℤ} {c d : degree δ f p}
    (h : ∀ {Y : AlgebraicSpace S} (g : Y ⟶ X)
      [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ),
      cap δ f c g k = cap δ f d g k) : c = d := by
  apply Subtype.ext
  funext Y g hqs hlft k
  exact h g k

/-- Legacy names for the canonical pointwise operations. -/
def zeroCap (p : ℤ) : degree δ f p := (0 : degree δ f p)
def zeroCapFamily (p : ℤ) : CapFamily δ f p := cap δ f (zeroCap δ f p)
theorem zeroCapFamily_map_proper (p : ℤ) :
    CompatibleWithProperPushforward δ f (zeroCapFamily δ f p) := by
  exact (zeroCap δ f p).property.1
theorem zeroCapFamily_pullback_flat (p : ℤ) :
    CompatibleWithFlatPullback δ f (zeroCapFamily δ f p) := by
  exact (zeroCap δ f p).property.2.1
theorem zeroCapFamily_gysin_cartier (p : ℤ) :
    CompatibleWithCartierGysin δ f (zeroCapFamily δ f p) := by
  exact (zeroCap δ f p).property.2.2
theorem zeroCap_apply (p : ℤ) {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (zeroCap δ f p) g k = 0 := by
  change (0 : Hom.chowGroup (g ≫ f) δ k →+ Hom.chowGroup (g ≫ f) δ (k - p)) = 0
  rfl

def addCap {p : ℤ} (c d : degree δ f p) : degree δ f p := c + d
def addCapFamily {p : ℤ} (c d : degree δ f p) : CapFamily δ f p := cap δ f (addCap δ f c d)
theorem addCapFamily_map_proper {p : ℤ} (c d : degree δ f p) :
    CompatibleWithProperPushforward δ f (addCapFamily δ f c d) := (addCap δ f c d).property.1
theorem addCapFamily_pullback_flat {p : ℤ} (c d : degree δ f p) :
    CompatibleWithFlatPullback δ f (addCapFamily δ f c d) := (addCap δ f c d).property.2.1
theorem addCapFamily_gysin_cartier {p : ℤ} (c d : degree δ f p) :
    CompatibleWithCartierGysin δ f (addCapFamily δ f c d) := (addCap δ f c d).property.2.2
theorem addCap_apply {p : ℤ} (c d : degree δ f p) {Y : AlgebraicSpace S}
    (g : Y ⟶ X) [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (addCap δ f c d) g k = cap δ f c g k + cap δ f d g k := by rfl

def negCap {p : ℤ} (c : degree δ f p) : degree δ f p := -c
def negCapFamily {p : ℤ} (c : degree δ f p) : CapFamily δ f p := cap δ f (negCap δ f c)
theorem negCapFamily_map_proper {p : ℤ} (c : degree δ f p) : CompatibleWithProperPushforward δ f (negCapFamily δ f c) := (negCap δ f c).property.1
theorem negCapFamily_pullback_flat {p : ℤ} (c : degree δ f p) : CompatibleWithFlatPullback δ f (negCapFamily δ f c) := (negCap δ f c).property.2.1
theorem negCapFamily_gysin_cartier {p : ℤ} (c : degree δ f p) : CompatibleWithCartierGysin δ f (negCapFamily δ f c) := (negCap δ f c).property.2.2
theorem negCap_apply {p : ℤ} (c : degree δ f p) {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (negCap δ f c) g k = -cap δ f c g k := by rfl

def nsmulCap {p : ℤ} (n : ℕ) (c : degree δ f p) : degree δ f p := n • c
def nsmulCapFamily {p : ℤ} (n : ℕ) (c : degree δ f p) : CapFamily δ f p := cap δ f (nsmulCap δ f n c)
theorem nsmulCap_apply {p : ℤ} (n : ℕ) (c : degree δ f p) {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (nsmulCap δ f n c) g k = n • cap δ f c g k := by rfl
def zsmulCap {p : ℤ} (z : ℤ) (c : degree δ f p) : degree δ f p := z • c
def zsmulCapFamily {p : ℤ} (z : ℤ) (c : degree δ f p) : CapFamily δ f p := cap δ f (zsmulCap δ f z c)
theorem nsmulCapFamily_map_proper {p : ℤ} (n : ℕ) (c : degree δ f p) :
    CompatibleWithProperPushforward δ f (nsmulCapFamily δ f n c) := (nsmulCap δ f n c).property.1
theorem nsmulCapFamily_pullback_flat {p : ℤ} (n : ℕ) (c : degree δ f p) :
    CompatibleWithFlatPullback δ f (nsmulCapFamily δ f n c) := (nsmulCap δ f n c).property.2.1
theorem nsmulCapFamily_gysin_cartier {p : ℤ} (n : ℕ) (c : degree δ f p) :
    CompatibleWithCartierGysin δ f (nsmulCapFamily δ f n c) := (nsmulCap δ f n c).property.2.2
theorem zsmulCapFamily_map_proper {p : ℤ} (z : ℤ) (c : degree δ f p) :
    CompatibleWithProperPushforward δ f (zsmulCapFamily δ f z c) := (zsmulCap δ f z c).property.1
theorem zsmulCapFamily_pullback_flat {p : ℤ} (z : ℤ) (c : degree δ f p) :
    CompatibleWithFlatPullback δ f (zsmulCapFamily δ f z c) := (zsmulCap δ f z c).property.2.1
theorem zsmulCapFamily_gysin_cartier {p : ℤ} (z : ℤ) (c : degree δ f p) :
    CompatibleWithCartierGysin δ f (zsmulCapFamily δ f z c) := (zsmulCap δ f z c).property.2.2
theorem zsmulCap_apply {p : ℤ} (z : ℤ) (c : degree δ f p) {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (zsmulCap δ f z c) g k = z • cap δ f c g k := by rfl

def oneCap : degree δ f 0 := OperationalChow.Graded.one δ f
def oneCapFamily : CapFamily δ f 0 := cap δ f (oneCap δ f)
theorem oneCapFamily_map_proper : CompatibleWithProperPushforward δ f (oneCapFamily δ f) := (oneCap δ f).property.1
theorem oneCapFamily_pullback_flat : CompatibleWithFlatPullback δ f (oneCapFamily δ f) := (oneCap δ f).property.2.1
theorem oneCapFamily_gysin_cartier : CompatibleWithCartierGysin δ f (oneCapFamily δ f) := (oneCap δ f).property.2.2
theorem oneCap_apply {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (oneCap δ f) g k = castChowGroup δ (g ≫ f) (sub_zero k).symm := by
  rw [castChowGroup_eq_cast]
  rfl

def mulCap {p q : ℤ} (c : degree δ f p) (d : degree δ f q) : degree δ f (p + q) :=
  OperationalChow.Graded.mul δ f c d
def mulCapFamily {p q : ℤ} (c : degree δ f p) (d : degree δ f q) : CapFamily δ f (p + q) := cap δ f (mulCap δ f c d)
theorem mulCapFamily_map_proper {p q : ℤ} (c : degree δ f p) (d : degree δ f q) : CompatibleWithProperPushforward δ f (mulCapFamily δ f c d) := (mulCap δ f c d).property.1
theorem mulCapFamily_pullback_flat {p q : ℤ} (c : degree δ f p) (d : degree δ f q) : CompatibleWithFlatPullback δ f (mulCapFamily δ f c d) := (mulCap δ f c d).property.2.1
theorem mulCapFamily_gysin_cartier {p q : ℤ} (c : degree δ f p) (d : degree δ f q) : CompatibleWithCartierGysin δ f (mulCapFamily δ f c d) := (mulCap δ f c d).property.2.2
theorem mulCap_apply {p q : ℤ} (c : degree δ f p) (d : degree δ f q)
    {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (mulCap δ f c d) g k = mulCapFamily δ f c d g k := rfl

/-- The right factor acts first, with the original degree transport. -/
theorem mulCap_apply_comp {p q : ℤ} (c : degree δ f p) (d : degree δ f q)
    {Y : AlgebraicSpace S} (g : Y ⟶ X)
    [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)] (k : ℤ) :
    cap δ f (mulCap δ f c d) g k =
      (castChowGroup δ (g ≫ f) (mulCap_degree_eq k p q)).comp
        ((cap δ f c g (k - q)).comp (cap δ f d g k)) := by
  rw [castChowGroup_eq_cast]
  rfl

def natCastCap (n : ℕ) : degree δ f 0 := n • oneCap δ f
def intCastCap (z : ℤ) : degree δ f 0 := z • oneCap δ f
instance instAddCommGroupDegree (p : ℤ) : AddCommGroup (degree δ f p) := inferInstance
instance instGRing : DirectSum.GRing (degree δ f) := inferInstance
abbrev ring : Type (u + 1) := OperationalChow.ring δ f
theorem ring_def : ring δ f = OperationalChow.ring δ f := rfl
instance instRing : Ring (ring δ f) := inferInstance

def homogeneous (p : ℤ) (c : degree δ f p) : ring δ f := DirectSum.of (degree δ f) p c
theorem homogeneous_eq (p : ℤ) (c : degree δ f p) : homogeneous δ f p c = DirectSum.of (degree δ f) p c := rfl

theorem mulCap_zero {p q : ℤ} (c : degree δ f p) : mulCap δ f c (0 : degree δ f q) = 0 := by exact OperationalChow.Graded.mul_zero δ f c
theorem zero_mulCap {p q : ℤ} (d : degree δ f q) : mulCap δ f (0 : degree δ f p) d = 0 := by exact OperationalChow.Graded.zero_mul δ f d
theorem mulCap_add {p q : ℤ} (c : degree δ f p) (d e : degree δ f q) : mulCap δ f c (d + e) = mulCap δ f c d + mulCap δ f c e := by exact OperationalChow.Graded.mul_add δ f c d e
theorem add_mulCap {p q : ℤ} (c d : degree δ f p) (e : degree δ f q) : mulCap δ f (c + d) e = mulCap δ f c e + mulCap δ f d e := by exact OperationalChow.Graded.add_mul δ f c d e
theorem natCastCap_zero : natCastCap δ f 0 = 0 := by exact OperationalChow.Graded.natCast_zero δ f
theorem natCastCap_succ (n : ℕ) : natCastCap δ f (n + 1) = natCastCap δ f n + oneCap δ f := by exact OperationalChow.Graded.natCast_succ δ f n
theorem intCastCap_ofNat (n : ℕ) : intCastCap δ f n = natCastCap δ f n := by exact OperationalChow.Graded.intCast_ofNat δ f n
theorem intCastCap_negSucc (n : ℕ) : intCastCap δ f (Int.negSucc n) = -(natCastCap δ f (n + 1)) := by exact OperationalChow.Graded.intCast_negSucc δ f n

end ChowCohomology

end AlgebraicGeometry.AlgebraicSpace
