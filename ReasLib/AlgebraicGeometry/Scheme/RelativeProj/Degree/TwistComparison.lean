module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Representability
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen

/-!
# Twist comparisons associated to fixed-degree relative projective quadruples

An associated morphism to a scheme representing relative projective spectrum pulls the
degree-`d` reindexing of the universal twist algebra back to the integral tensor-power algebra
of the quadruple's invertible module.  Compatibility records the induced pushforward diagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeProjDegreeQuadruple

variable {S : Scheme.{u}}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {d : ℕ}

/-- A morphism to a representing scheme is associated to a fixed-degree quadruple when it lies
over the quadruple's structure morphism and pulls the represented universal point back from the
ambient functor to a degree-chart point representing that quadruple. -/
def IsAssociatedMorphism
    [F : RelativeProjFunctor S 𝒜] (hd : 1 ≤ d)
    (associatedToQuadruples :
      (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    {X T : Scheme.{u}} (π : X ⟶ S)
    (representedPoint : F.toFunctor.obj (op X))
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (r : T ⟶ X) : Prop :=
  r ≫ π = q.morphism ∧
    ∃ degreePoint : (F.degreeFunctor ⟨d, hd⟩).toFunctor.obj (op T),
      associatedToQuadruples.associated T degreePoint q ∧
        (F.degreeToFunctor ⟨d, hd⟩).app (op T) degreePoint =
          F.toFunctor.map (op r) representedPoint

/-- Association with a representing morphism is exactly the over-base equality together with a
degree-chart point representing the quadruple and mapping to the pulled-back universal point. -/
theorem isAssociatedMorphism_spec
    [F : RelativeProjFunctor S 𝒜] (hd : 1 ≤ d)
    (associatedToQuadruples :
      (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    {X T : Scheme.{u}} (π : X ⟶ S)
    (representedPoint : F.toFunctor.obj (op X))
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (r : T ⟶ X) :
    IsAssociatedMorphism hd associatedToQuadruples π representedPoint q r ↔
      r ≫ π = q.morphism ∧
        ∃ degreePoint : (F.degreeFunctor ⟨d, hd⟩).toFunctor.obj (op T),
          associatedToQuadruples.associated T degreePoint q ∧
            (F.degreeToFunctor ⟨d, hd⟩).app (op T) degreePoint =
              F.toFunctor.map (op r) representedPoint := Iff.rfl

section UniversalCharts

variable {A σ : S.affineOpens → Type u}
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
variable [∀ U, GradedRing (sectionGrading U)]
variable {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
variable {model : ∀ (U : S.affineOpens) (n : ℕ),
  (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
variable {X : Scheme.{u}} {π : X ⟶ S}
variable (presentation : Scheme.RelativeProjTwist.Presentation
  𝒜 A σ sectionGrading P model π)

/-- The actual degree open in the specified affine section-ring chart. -/
abbrev twistChart (U : S.affineOpens) (d : ℕ) : Scheme.{u} :=
  (Proj.degreeOpen (sectionGrading U) d).toScheme

/-- Include the degree open using the inverse of the presentation's specified chart map. -/
def twistChartInclusion (U : S.affineOpens) (d : ℕ) :
    twistChart (sectionGrading := sectionGrading) U d ⟶ X :=
  (Proj.degreeOpen (sectionGrading U) d).ι ≫
    (presentation.localSchemeIso U).inv ≫ (π ⁻¹ᵁ (U : S.Opens)).ι

/-- The universal degree-d line is the restriction of this presentation's degree-d twist. -/
def twistChartLine (U : S.affineOpens) (d : ℕ) :
    (twistChart (sectionGrading := sectionGrading) U d).Modules :=
  (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
    (presentation.twistAlgebra (d : ℤ))

/-- The unit map of the actual pulled-back twist algebra. -/
def twistChartUnitHom (U : S.affineOpens) (d : ℕ) :
    SheafOfModules.unit (twistChart (sectionGrading := sectionGrading) U d).ringCatSheaf ⟶
      (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
        (presentation.twistAlgebra 0) :=
  let B := Scheme.Modules.GradedAlgebra.pullback
    (twistChartInclusion presentation U d) presentation.twistAlgebra
  (B 0).unitHomEquiv.symm ((B 0).val.sectionsMk B.one (fun _ _ g ↦ B.map_one g))

/-- Iterated multiplication in the specified pulled-back twist algebra. The only transports
are arithmetic equalities of degrees; no comparison is selected from an existence theorem. -/
def twistChartPowerHom (U : S.affineOpens) (d : ℕ) : (n : ℕ) →
    (RingedSpace.TensorPower.sheaf (twistChartLine presentation U d) n ⟶
      (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
        (presentation.twistAlgebra ((n : ℤ) * (d : ℤ)))) :=
  Nat.rec
    (twistChartUnitHom presentation U d ≫
      eqToHom (congrArg
        (fun k ↦ (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
          (presentation.twistAlgebra k)) (Int.zero_mul (d : ℤ)).symm))
    (fun n f ↦ (𝟙 _ ⊗ₘ f) ≫
      GradedAlgebraSheaf.mulHom
        (Scheme.Modules.GradedAlgebra.pullback
          (twistChartInclusion presentation U d) presentation.twistAlgebra)
        (d : ℤ) ((n : ℤ) * (d : ℤ)) ≫
      eqToHom (congrArg
        (fun k ↦ (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
          (presentation.twistAlgebra k))
        (by simp [add_mul, add_comm] :
          (d : ℤ) + (n : ℤ) * (d : ℤ) = ((n + 1 : ℕ) : ℤ) * (d : ℤ))))

@[simp]
theorem twistChartPowerHom_zero (U : S.affineOpens) (d : ℕ) :
    twistChartPowerHom presentation U d 0 =
      twistChartUnitHom presentation U d ≫
        eqToHom (congrArg
          (fun k ↦ (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
            (presentation.twistAlgebra k)) (Int.zero_mul (d : ℤ)).symm) := rfl

theorem twistChartPowerHom_succ (U : S.affineOpens) (d n : ℕ) :
    twistChartPowerHom presentation U d (n + 1) =
      (𝟙 _ ⊗ₘ twistChartPowerHom presentation U d n) ≫
        GradedAlgebraSheaf.mulHom
          (Scheme.Modules.GradedAlgebra.pullback
            (twistChartInclusion presentation U d) presentation.twistAlgebra)
          (d : ℤ) ((n : ℤ) * (d : ℤ)) ≫
        eqToHom (congrArg
          (fun k ↦ (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
            (presentation.twistAlgebra k))
          (by simp [add_mul, add_comm] :
            (d : ℤ) + (n : ℤ) * (d : ℤ) = ((n + 1 : ℕ) : ℤ) * (d : ℤ))) := rfl

/-- The affine twist comparison identifies this module with the degree-d Serre line on the
actual degree open, where degree-d homogeneous sections trivialize it. -/
theorem twistChartLine_invertible (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) :
    Scheme.Modules.Invertible (twistChartLine presentation U d) := sorry

/-- On the degree open, the specified iterated multiplication maps are isomorphisms.
This is the named certificate for taking their unique inverses (D1). -/
theorem twistChartPowerHom_isIso (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    IsIso (twistChartPowerHom presentation U d n) := sorry

/-- Invert precisely the displayed multiplication map on the displayed open. -/
def twistChartPowerIso (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    RingedSpace.TensorPower.sheaf (twistChartLine presentation U d) n ≅
      (Scheme.Modules.pullback (twistChartInclusion presentation U d)).obj
        (presentation.twistAlgebra ((n : ℤ) * (d : ℤ))) :=
  @asIso _ _ _ _ (twistChartPowerHom presentation U d n)
    (twistChartPowerHom_isIso presentation U d hd n)

/-- Restrict the actual universal homogeneous map and express it in tensor powers using
the inverse of the specified multiplication. This is the presentation version of the
affine `RelativeProjAffineSectionRing.universalHom`. -/
def twistChartHom (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (Scheme.Modules.pullback (twistChartInclusion presentation U d ≫ π)).obj
        (𝒜 (Int.ofNat (n * d))) ⟶
      RingedSpace.TensorPower.sheaf (twistChartLine presentation U d) n :=
  (Scheme.Modules.pullbackComp (twistChartInclusion presentation U d) π).inv.app
      (𝒜 (Int.ofNat (n * d))) ≫
    (Scheme.Modules.pullback (twistChartInclusion presentation U d)).map
      (((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm
        (presentation.psi.hom (n * d)) ≫
          eqToHom (congrArg presentation.twistAlgebra (Int.natCast_mul n d))) ≫
    (twistChartPowerIso presentation U d hd n).inv

/-- The pushforward form of that same map, as in the affine `universalPsi`. -/
def twistChartPsi (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    𝒜 (Int.ofNat (n * d)) ⟶
      (Scheme.Modules.pushforward (twistChartInclusion presentation U d ≫ π)).obj
        (RingedSpace.TensorPower.sheaf (twistChartLine presentation U d) n) :=
  (Scheme.Modules.pullbackPushforwardAdjunction
    (twistChartInclusion presentation U d ≫ π)).homEquiv _ _
      (twistChartHom presentation U d hd n)

theorem twistChartPsi_map_one (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d)
    (V : S.Opens) :
    (((twistChartPsi presentation U d hd 0).val.app (op V)).hom)
        (Eq.mp (sourceZeroSectionEq 𝒜 V d) (𝒜.one (op V))) =
      TensorPower.oneSection _ (twistChartLine presentation U d)
        (op ((twistChartInclusion presentation U d ≫ π) ⁻¹ᵁ V)) := sorry

theorem twistChartPsi_map_mul (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d)
    (V : S.Opens) (i j : ℕ)
    (x : Γ(𝒜 (Int.ofNat (i * d)), V)) (y : Γ(𝒜 (Int.ofNat (j * d)), V)) :
    (((twistChartPsi presentation U d hd (i + j)).val.app (op V)).hom)
        (Eq.mp (sourceMulSectionEq 𝒜 V i j d)
          (𝒜.mul (op V) (Int.ofNat (i * d)) (Int.ofNat (j * d)) x y)) =
      TensorPower.mulSection _ (twistChartLine presentation U d)
        (op ((twistChartInclusion presentation U d ≫ π) ⁻¹ᵁ V)) i j
        (((twistChartPsi presentation U d hd i).val.app (op V)).hom x)
        (((twistChartPsi presentation U d hd j).val.app (op V)).hom y) := sorry

/-- The degree-d sections generate the restricted line on this degree open. -/
theorem twistChartHom_one_epi (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) :
    Epi (twistChartHom presentation U d hd 1) := sorry

/-- The specified universal family on a degree chart. All data fields are computed from
the presentation, including its psi; the remaining obligations are named propositions. -/
def twistChartQuadruple (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d) :
    RelativeProjDegreeQuadruple 𝒜 d (twistChart (sectionGrading := sectionGrading) U d) where
  morphism := twistChartInclusion presentation U d ≫ π
  lineBundle := twistChartLine presentation U d
  lineBundle_invertible := twistChartLine_invertible presentation U d hd
  psi := twistChartPsi presentation U d hd
  psi_map_one := twistChartPsi_map_one presentation U d hd
  psi_map_mul := twistChartPsi_map_mul presentation U d hd
  degreeOneMap := twistChartHom presentation U d hd 1
  degreeOneMap_spec := rfl
  degreeOne_surjective := twistChartHom_one_epi presentation U d hd

/-- The represented point is normalized on the actual degree charts by the universal family
formed from this presentation's psi. The same classification is used here and in association.
This is invariant under compatible transport of the representing object; no reprx is fixed. -/
def IsCanonicalTwistUniversalPoint
    (d : ℕ) (hd : 1 ≤ d) [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op X)) : Prop :=
  ∀ U : S.affineOpens,
    (F.degreeToFunctor ⟨d, hd⟩).app
        (op (twistChart (sectionGrading := sectionGrading) U d))
        (associatedToQuadruples.classify _ (twistChartQuadruple presentation U d hd)) =
      F.toFunctor.map (op (twistChartInclusion presentation U d)) representedPoint

/-- Over an affine base, re-express the same normalization using the existing affine
universal point and the fraction classifier of the specified quadruple. This rewriting alone
does not assert that the presentation's degree charts represent the full degree functor. -/
theorem isCanonicalTwistUniversalPoint_iff_affine
    [𝒜.IsCommutative] [IsAffine S]
    (d : ℕ) (hd : 1 ≤ d) [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op X)) :
    IsCanonicalTwistUniversalPoint presentation d hd associatedToQuadruples representedPoint ↔
      ∀ U : S.affineOpens,
        (F.degreeToFunctor ⟨d, hd⟩).app
            (op (twistChart (sectionGrading := sectionGrading) U d))
            ((F.degreeFunctor ⟨d, hd⟩).toFunctor.map
              (Scheme.RelativeProjAffineSectionRing.classifyingMorphism 𝒜
                (F.degreeFunctor ⟨d, hd⟩).algebra_isQuasicoherent hd
                (twistChartQuadruple presentation U d hd)).op
              (Scheme.RelativeProjDegreeFunctor.chartUniversalPoint 𝒜
                (F.degreeFunctor ⟨d, hd⟩) associatedToQuadruples)) =
          F.toFunctor.map (op (twistChartInclusion presentation U d)) representedPoint := by
  unfold IsCanonicalTwistUniversalPoint
  simp only [Scheme.RelativeProjDegreeFunctor.classify_eq_map_chartUniversalPoint]

end UniversalCharts

/-- The integral tensor powers of the invertible module in a quadruple, as a graded algebra
sheaf with the invertibility witness supplied explicitly. -/
noncomputable def tensorPowerGradedAlgebra
    {T : Scheme.{u}} (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    GradedAlgebraSheaf.{u, u} T.sheaf ℤ :=
  @RingedSpace.InvertiblePower.gradedAlgebra _ q.lineBundle
    (Scheme.Modules.Invertible.ringedSpaceIsInvertible q.lineBundle_invertible)

/-- The degree-`n` part of the tensor-power graded algebra is the `n`th integral tensor power. -/
@[simp]
theorem tensorPowerGradedAlgebra_apply
    {T : Scheme.{u}} (q : RelativeProjDegreeQuadruple 𝒜 d T) (n : ℤ) :
    tensorPowerGradedAlgebra q n =
      @RingedSpace.InvertiblePower.sheaf _ q.lineBundle
        (Scheme.Modules.Invertible.ringedSpaceIsInvertible q.lineBundle_invertible) n := rfl

/-- A graded-algebra comparison between the pulled-back degree-`d` universal twists and the
integral tensor powers of the invertible module in a quadruple. -/
def TwistComparison
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
    {X T : Scheme.{u}} {π : X ⟶ S}
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model π)
    (r : T ⟶ X) (q : RelativeProjDegreeQuadruple 𝒜 d T) : Type u :=
  Scheme.RelativeProjGradedPullback r
    (GradedAlgebraSheaf.veronese (𝒪 := X.sheaf) presentation.twistAlgebra d)
    (tensorPowerGradedAlgebra q)

/-- The source degree of a twist comparison is the pullback of the universal twist in degree
`n * d`. -/
@[simp]
theorem twistComparison_source_apply
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
    {X : Scheme.{u}} {π : X ⟶ S}
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model π) (n : ℤ) :
    GradedAlgebraSheaf.veronese (𝒪 := X.sheaf) presentation.twistAlgebra d n =
      presentation.twistAlgebra (n * Int.ofNat d) := rfl

/-- The degree-`n` pushforward map induced by a twist comparison and an equality of structure
morphisms. -/
noncomputable def twistComparisonPushforwardHom
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
    {X T : Scheme.{u}} {π : X ⟶ S}
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model π)
    (r : T ⟶ X) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (θ : TwistComparison presentation r q) (h_over : r ≫ π = q.morphism)
    (n : ℕ) :
    (Scheme.Modules.pushforward π).obj
        (presentation.twistAlgebra (Int.ofNat (n * d))) ⟶
      (Scheme.Modules.pushforward q.morphism).obj
        (RingedSpace.TensorPower.sheaf q.lineBundle n) :=
  let M := presentation.twistAlgebra ((n : ℤ) * Int.ofNat d)
  let integralPower := tensorPowerGradedAlgebra q (n : ℤ)
  let adjointHom : M ⟶ (Scheme.Modules.pushforward r).obj integralPower :=
    ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv M integralPower)
      ((θ.degreeIso (n : ℤ)).hom)
  (Scheme.Modules.pushforward π).map
      (eqToHom (congrArg presentation.twistAlgebra (Int.natCast_mul n d))) ≫
    (Scheme.Modules.pushforward π).map adjointHom ≫
    (Scheme.Modules.pushforwardComp r π).hom.app integralPower ≫
    (Scheme.Modules.pushforwardCongr h_over).hom.app integralPower ≫
    (Scheme.Modules.pushforward q.morphism).map
      ((@RingedSpace.InvertiblePower.natIso _ q.lineBundle
        (Scheme.Modules.Invertible.ringedSpaceIsInvertible q.lineBundle_invertible) n).inv)

/-- A twist comparison is compatible with the quadruple when it lies over the same base
morphism and the induced pushforward map agrees degreewise with the quadruple's map. -/
def IsCompatibleTwistComparison
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
    {X T : Scheme.{u}} {π : X ⟶ S}
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model π)
    (r : T ⟶ X) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (θ : TwistComparison presentation r q) : Prop :=
  ∃ h_over : r ≫ π = q.morphism,
    ∀ n : ℕ,
      presentation.psi.hom (n * d) ≫
          twistComparisonPushforwardHom presentation r q θ h_over n =
        q.psi n

/-- Compatibility exposes both the over-base equality and every degree of the commutative
pushforward diagram. -/
theorem twistComparison_spec
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
    {model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃ sectionGrading U n}
    {X T : Scheme.{u}} {π : X ⟶ S}
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model π)
    (r : T ⟶ X) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (θ : TwistComparison presentation r q) :
    IsCompatibleTwistComparison presentation r q θ ↔
      ∃ h_over : r ≫ π = q.morphism,
        ∀ n : ℕ,
          presentation.psi.hom (n * d) ≫
              twistComparisonPushforwardHom presentation r q θ h_over n =
            q.psi n := Iff.rfl

section PsiLocalComparison

variable
    (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]
    (d : ℕ) (hd : 1 ≤ d) [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples :
      (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
    (model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃+ sectionGrading U n)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    {X : Scheme.{u}} (π : X ⟶ S)
    (representedPoint : F.toFunctor.obj (op X))
    (representedPoint_isUniversal : F.toFunctor.IsRepresentedBy representedPoint)
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P (fun U n ↦ (model U n).toEquiv) π)
    (representedPoint_isCanonical : IsCanonicalTwistUniversalPoint
      presentation d hd associatedToQuadruples representedPoint)
    {T : Scheme.{u}} (q : RelativeProjDegreeQuadruple 𝒜 d T) (r : T ⟶ X)
    (h_assoc : IsAssociatedMorphism hd associatedToQuadruples π representedPoint q r)

/-- The universal degree-one map, pulled back along the specified associated morphism.
Its source agrees with the source of `q.degreeOneMap`; it uses the presentation's psi. -/
def psiLocalSourceHom :
    (Scheme.Modules.pullback q.morphism).obj (𝒜 (Int.ofNat (1 * d))) ⟶
      (Scheme.Modules.pullback r).obj (presentation.twistAlgebra (d : ℤ)) :=
  (Scheme.Modules.pullbackCongr h_assoc.1.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp r π).inv.app _ ≫
    (Scheme.Modules.pullback r).map
      (((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm
        (presentation.psi.hom (1 * d)) ≫
          eqToHom (congrArg presentation.twistAlgebra
            (by simp : (Int.ofNat (1 * d)) = (d : ℤ))))

/-- The target generator is computed by the actual degree-one epimorphism of the quadruple. -/
def psiLocalTargetSection
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) : q.lineBundle.sections :=
  SheafOfModules.sectionsMap
    (q.degreeOneMap ≫ (RingedSpace.TensorPower.oneIso q.lineBundle).hom) a

/-- The source generator is computed from the given presentation's universal psi. -/
def psiLocalSourceSection
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :
    ((Scheme.Modules.pullback r).obj (presentation.twistAlgebra (d : ℤ))).sections :=
  SheafOfModules.sectionsMap (psiLocalSourceHom 𝒜 d hd associatedToQuadruples
    sectionGrading P model π representedPoint presentation q r h_assoc) a

/-- The actual nonvanishing open of the psi-image of a specified input section. -/
def psiLocalOpen
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) : T.Opens :=
  q.lineBundle_invertible.sectionNonvanishingOpen
    ((psiLocalTargetSection 𝒜 d q a).1 (op ⊤))

/-- Multiplication by the target psi-generator on its actual nonvanishing open. -/
def psiLocalTargetTrivialization
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :=
  RingedSpace.sectionOverHom T.toRingedSpace q.lineBundle
    (RingedSpace.sectionFromTop q.lineBundle
      ((psiLocalTargetSection 𝒜 d q a).1 (op ⊤))) (psiLocalOpen 𝒜 d q a)

theorem psiLocalTargetTrivialization_isIso
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :
    IsIso (psiLocalTargetTrivialization 𝒜 d q a) := by
  letI := q.lineBundle_invertible
  exact Scheme.Modules.Invertible.isIso_sectionOverHom_sectionNonvanishingOpen
    ((psiLocalTargetSection 𝒜 d q a).1 (op ⊤))

/-- Multiplication by the source psi-generator on the same specified open. -/
def psiLocalSourceTrivialization
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :=
  RingedSpace.sectionOverHom T.toRingedSpace
    ((Scheme.Modules.pullback r).obj (presentation.twistAlgebra (d : ℤ)))
    (psiLocalSourceSection 𝒜 d hd associatedToQuadruples
    sectionGrading P model π representedPoint presentation q r h_assoc a) (psiLocalOpen 𝒜 d q a)

include hModel representedPoint_isUniversal representedPoint_isCanonical in
/-- Association with the psi-normalized universal family identifies the two generator
loci. This certificate concerns the displayed section morphism, not a chosen comparison. -/
theorem psiLocalSourceTrivialization_isIso
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :
    IsIso (psiLocalSourceTrivialization 𝒜 d hd associatedToQuadruples
    sectionGrading P model π representedPoint presentation q r h_assoc a) := sorry

/-- The specified local line comparison sends the universal psi-generator to the
quadruple's psi-generator. Only the unique inverse of that displayed generator map is used. -/
def psiLocalLineIso
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :=
  (@asIso _ _ _ _ (psiLocalSourceTrivialization 𝒜 d hd associatedToQuadruples
    sectionGrading P model π representedPoint presentation q r h_assoc a)
    (psiLocalSourceTrivialization_isIso 𝒜 d hd associatedToQuadruples
    sectionGrading P model π representedPoint presentation q r h_assoc
      (hModel := hModel) (representedPoint_isUniversal := representedPoint_isUniversal)
      (representedPoint_isCanonical := representedPoint_isCanonical) a)).symm ≪≫
    @asIso _ _ _ _ (psiLocalTargetTrivialization 𝒜 d q a)
      (psiLocalTargetTrivialization_isIso 𝒜 d q a)

/-- Generator normalization: the comparison intertwines the two specified
multiplication-by-generator maps. In particular it cannot be freely rescaled in degree one. -/
theorem psiLocalLineIso_generator
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections) :
    psiLocalSourceTrivialization 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc a ≫
      (psiLocalLineIso 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc
        (hModel := hModel) (representedPoint_isUniversal := representedPoint_isUniversal)
        (representedPoint_isCanonical := representedPoint_isCanonical) a).hom =
      psiLocalTargetTrivialization 𝒜 d q a := by
  simp [psiLocalLineIso]

/-- The generator formula uniquely determines the local morphism; a rescaled
comparison can satisfy it only when it equals the displayed comparison. -/
theorem psiLocalLineIso_unique
    (a : ((Scheme.Modules.pullback q.morphism).obj
      (𝒜 (Int.ofNat (1 * d)))).sections)
    (f : ((Scheme.Modules.pullback r).obj
        (presentation.twistAlgebra (d : ℤ))).over (psiLocalOpen 𝒜 d q a) ⟶
      q.lineBundle.over (psiLocalOpen 𝒜 d q a))
    (hf : psiLocalSourceTrivialization 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc a ≫ f =
      psiLocalTargetTrivialization 𝒜 d q a) :
    f = (psiLocalLineIso 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc (hModel := hModel) (representedPoint_isUniversal := representedPoint_isUniversal)
        (representedPoint_isCanonical := representedPoint_isCanonical) a).hom := by
  letI := psiLocalSourceTrivialization_isIso 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc (hModel := hModel) (representedPoint_isUniversal := representedPoint_isUniversal)
        (representedPoint_isCanonical := representedPoint_isCanonical) a
  apply (cancel_epi (psiLocalSourceTrivialization 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc a)).mp
  exact hf.trans (psiLocalLineIso_generator 𝒜 d hd associatedToQuadruples
      sectionGrading P model π representedPoint presentation q r h_assoc (hModel := hModel) (representedPoint_isUniversal := representedPoint_isUniversal)
        (representedPoint_isCanonical := representedPoint_isCanonical) a).symm

end PsiLocalComparison

/-- An associated morphism determines a unique graded-algebra comparison with the integral
powers of its line bundle, provided the represented point is normalized by the specified
presentation's universal family on the actual degree charts (Stacks 01O1). The additive
models preserve the unit and all homogeneous products, so these charts come from the full
graded section algebra and represent the entire fixed-degree functor. -/
theorem existsUnique_twistComparison_of_isAssociatedMorphism
    (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]
    (d : ℕ) (hd : 1 ≤ d) [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples :
      (F.degreeFunctor ⟨d, hd⟩).IsAssociatedToQuadruples)
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
    (model : ∀ (U : S.affineOpens) (n : ℕ),
      (𝒜 (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃+ sectionGrading U n)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    {X : Scheme.{u}} (π : X ⟶ S)
    (representedPoint : F.toFunctor.obj (op X))
    (representedPoint_isUniversal : F.toFunctor.IsRepresentedBy representedPoint)
    (presentation : Scheme.RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P (fun U n ↦ (model U n).toEquiv) π)
    (representedPoint_isCanonical : IsCanonicalTwistUniversalPoint
      presentation d hd associatedToQuadruples representedPoint)
    {T : Scheme.{u}} (q : RelativeProjDegreeQuadruple 𝒜 d T) (r : T ⟶ X)
    (h_assoc : IsAssociatedMorphism hd associatedToQuadruples π representedPoint q r) :
    ∃! θ : TwistComparison presentation r q,
      IsCompatibleTwistComparison presentation r q θ := sorry

end AlgebraicGeometry.RelativeProjDegreeQuadruple
