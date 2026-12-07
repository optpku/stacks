module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenBaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentations of relative projective spectra

This file packages affine-local presentations of a scheme morphism by projective spectra of
graded rings over affine base rings.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} {p : X ⟶ S}

/-- An explicit graded-ring model over an affine base ring. -/
structure AbsoluteProjModel where
  /-- The affine base ring. -/
  baseRing : CommRingCat.{u}
  /-- The ambient commutative graded ring. -/
  ring : CommRingCat.{u}
  /-- The type of graded pieces in the ambient ring. -/
  grade : Type u
  /-- Each graded piece is a subset of the ambient ring. -/
  gradeSetLike : SetLike grade ring
  /-- The graded pieces are additive subgroups of the ambient ring. -/
  gradeAddSubgroupClass : AddSubgroupClass grade ring
  /-- The nonnegative grading of the ambient ring. -/
  grading : ℕ → grade
  /-- The grading is multiplicative and decomposes the ambient ring. -/
  grading_inst : GradedRing grading
  /-- The ring map from the affine base ring to the ambient graded ring. -/
  baseToRing : baseRing ⟶ ring
  /-- The image of the affine base ring lies in degree zero. -/
  baseToRing_mem_zero : ∀ r : baseRing, baseToRing r ∈ grading 0

namespace AbsoluteProjModel

/-- The degree-zero component of an explicit graded-ring model, as a commutative ring. -/
def degreeZeroRing (D : AbsoluteProjModel) : CommRingCat.{u} :=
  @CommRingCat.of
    { x : D.ring //
      x ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading 0) }
    (@SetLike.GradeZero.instCommRing ℕ D.grade D.ring D.ring.commRing inferInstance
      D.gradeSetLike D.gradeAddSubgroupClass D.grading D.grading_inst.toGradedMonoid)

/-- The projective spectrum of an explicit affine graded-ring model. -/
def proj (D : AbsoluteProjModel) : Scheme.{u} :=
  @AlgebraicGeometry.Proj D.ring D.grade D.ring.commRing D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst

/-- The spectrum of the degree-zero component of an explicit graded-ring model. -/
def specZero (D : AbsoluteProjModel) : Scheme.{u} :=
  AlgebraicGeometry.Spec D.degreeZeroRing

/-- The canonical morphism from the projective spectrum to the degree-zero spectrum. -/
def toSpecZero (D : AbsoluteProjModel) : D.proj ⟶ D.specZero :=
  @AlgebraicGeometry.Proj.toSpecZero D.grade D.ring D.ring.commRing D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst

/-- The spectrum of the affine base ring of an explicit graded-ring model. -/
def specBase (D : AbsoluteProjModel) : Scheme.{u} :=
  AlgebraicGeometry.Spec D.baseRing

/-- The ring map from the affine base ring to the degree-zero component. -/
def baseToZero (D : AbsoluteProjModel) : D.baseRing ⟶ D.degreeZeroRing :=
  @CommRingCat.ofHom D.baseRing D.degreeZeroRing
    D.baseRing.commRing D.degreeZeroRing.commRing
    { toFun := fun r ↦ ⟨D.baseToRing r, D.baseToRing_mem_zero r⟩
      map_one' := Subtype.ext D.baseToRing.hom.map_one
      map_mul' := fun x y ↦ Subtype.ext (D.baseToRing.hom.map_mul x y)
      map_zero' := Subtype.ext D.baseToRing.hom.map_zero
      map_add' := fun x y ↦ Subtype.ext (D.baseToRing.hom.map_add x y) }

/-- The structural morphism from the projective spectrum to the affine base spectrum. -/
def toSpecBase (D : AbsoluteProjModel) : D.proj ⟶ D.specBase :=
  D.toSpecZero ≫ AlgebraicGeometry.Spec.map D.baseToZero

/-- The canonical algebra of Serre twists of the model's graded ring. -/
def twistAlgebra (D : AbsoluteProjModel) :
    SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} D.proj.sheaf :=
  @Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing
    D.ring D.grade D.ring.commRing D.gradeSetLike D.gradeAddSubgroupClass
    D.grading D.grading_inst

/-- The canonical homogeneous section `a/1` on the model's projective spectrum. -/
def degreeSection (D : AbsoluteProjModel) (n : ℕ) :
    { x : D.ring // x ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading n) } →
      Γ(D.twistAlgebra (n : ℤ), ⊤) :=
  @Proj.AssociatedModule.CanonicalAlgebra.degreeSection
    D.ring D.grade D.ring.commRing D.gradeSetLike D.gradeAddSubgroupClass
    D.grading D.grading_inst n

/-- The structural morphism of an explicit affine projective-spectrum model is separated. -/
theorem isSeparated_toSpecBase (D : AbsoluteProjModel) :
    IsSeparated D.toSpecBase := sorry

end AbsoluteProjModel

/-- An affine-local identification of a scheme morphism with the projective spectrum of an
explicit graded-ring model over the affine base. -/
structure RelativeProjAffineChartAt
    (p : X ⟶ S)
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u}
      (AlgebraicGeometry.Scheme.schemeCommRingSheaf S))
    (s : S) where
  /-- An affine neighbourhood of the chosen point in the base. -/
  baseOpen : S.affineOpens
  /-- The affine neighbourhood contains the chosen point. -/
  mem_baseOpen : s ∈ (baseOpen : S.Opens)
  /-- The graded-ring model over the affine base. -/
  affineAlgebra : AbsoluteProjModel
  /-- The inverse image of the affine base is identified with the projective spectrum of the
  graded-ring model. -/
  sourceIso : (p ⁻¹ᵁ (baseOpen : S.Opens)).toScheme ≅ affineAlgebra.proj
  /-- The affine base is identified with the spectrum of the model's base ring. -/
  targetIso : (baseOpen : S.Opens).toScheme ≅ affineAlgebra.specBase
  /-- Under the chosen identifications, the restricted morphism agrees with the projective
  spectrum's structural morphism to the affine base. -/
  localProj_comm :
    sourceIso.hom ≫ affineAlgebra.toSpecBase =
      (p ∣_ (baseOpen : S.Opens)) ≫ targetIso.hom
  /-- On the affine base, each nonnegative graded piece agrees with the corresponding piece of
  the explicit graded-ring model. -/
  degreePieceSectionsIso :
    ∀ d : ℕ,
      @AddEquiv
        ((𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (baseOpen : S.Opens)))
        { x : affineAlgebra.ring //
          x ∈ @SetLike.coe affineAlgebra.grade affineAlgebra.ring
            affineAlgebra.gradeSetLike (affineAlgebra.grading d) }
        inferInstance
        (@AddMemClass.add affineAlgebra.ring affineAlgebra.grade inferInstance
          affineAlgebra.gradeSetLike
          affineAlgebra.gradeAddSubgroupClass.toAddMemClass
          (affineAlgebra.grading d))
  /-- The degreewise additive identifications preserve the graded unit and homogeneous
  multiplication. -/
  isAffineOpenSectionModel :
    @AffineOpenSectionProj.IsAffineOpenSectionModel
      S affineAlgebra.ring affineAlgebra.grade affineAlgebra.ring.commRing
      affineAlgebra.gradeSetLike affineAlgebra.gradeAddSubgroupClass
      affineAlgebra.grading affineAlgebra.grading_inst 𝒜 baseOpen
      degreePieceSectionsIso
  /-- The model's base map is the scalar map of the algebra sheaf. This equality is on
  the whole degree-zero spectrum, so it also constrains components invisible to Proj. -/
  baseMap_comm :
    AlgebraicGeometry.Spec.map affineAlgebra.baseToZero ≫ targetIso.inv =
      AlgebraicGeometry.Spec.map
        (@CommRingCat.ofHom
          (S.presheaf.obj (Opposite.op (baseOpen : S.Opens)))
          affineAlgebra.degreeZeroRing
          (S.presheaf.obj (Opposite.op (baseOpen : S.Opens))).commRing
          affineAlgebra.degreeZeroRing.commRing
          (@AffineOpenSectionProj.degreeZeroStructureMap
            S affineAlgebra.ring affineAlgebra.grade
            affineAlgebra.ring.commRing affineAlgebra.gradeSetLike
            affineAlgebra.gradeAddSubgroupClass affineAlgebra.grading
            affineAlgebra.grading_inst 𝒜 baseOpen degreePieceSectionsIso
            isAffineOpenSectionModel)) ≫ baseOpen.2.isoSpec.inv

namespace RelativeProjAffineChartAt

variable
  {A : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u}
    (AlgebraicGeometry.Scheme.schemeCommRingSheaf S)}
  {s : S}

/-- The morphism from the source of an affine chart to the spectrum of its model's base ring,
expressed in the projective-spectrum coordinates of the chart. -/
def modelMorphism (C : RelativeProjAffineChartAt p A s) :
    (p ⁻¹ᵁ (C.baseOpen : S.Opens)).toScheme ⟶ C.affineAlgebra.specBase :=
  C.sourceIso.hom ≫ C.affineAlgebra.toSpecBase

/-- The model-coordinate morphism of an affine chart agrees with the restricted morphism
followed by the chart's target identification. -/
theorem modelMorphism_eq (C : RelativeProjAffineChartAt p A s) :
    C.modelMorphism = (p ∣_ (C.baseOpen : S.Opens)) ≫ C.targetIso.hom :=
  C.localProj_comm

/-- The displayed affine Proj maps to the actual total space through its stored chart. -/
def modelToSource (C : RelativeProjAffineChartAt p A s) : C.affineAlgebra.proj ⟶ X :=
  C.sourceIso.inv ≫ (p ⁻¹ᵁ (C.baseOpen : S.Opens)).ι

@[reassoc]
theorem modelToSource_over (C : RelativeProjAffineChartAt p A s) :
    C.modelToSource ≫ p =
      C.affineAlgebra.toSpecBase ≫ C.targetIso.inv ≫ (C.baseOpen : S.Opens).ι := by
  have h := congrArg (fun k => C.sourceIso.inv ≫ k ≫ C.targetIso.inv) C.localProj_comm
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] at h
  simp only [modelToSource, Category.assoc, ← morphismRestrict_ι]
  rw [← Category.assoc, ← h]
  simp only [Category.assoc]

/-- Pull a canonical Serre-twist section to the chart and apply its comparison, then
regard it as a section of the pushforward over the chart's base open. -/
abbrev sectionComparison (C : RelativeProjAffineChartAt p A s) (T : X.Modules) (n : ℤ)
    (e : (Scheme.Modules.pullback C.sourceIso.hom).obj (C.affineAlgebra.twistAlgebra n) ≅
      Scheme.Modules.restrict T (p ⁻¹ᵁ (C.baseOpen : S.Opens)).ι)
    (x : Γ(C.affineAlgebra.twistAlgebra n, ⊤)) :
    Γ((Scheme.Modules.pushforward p).obj T, (C.baseOpen : S.Opens)) :=
  Eq.mp
    (congrArg (fun V : X.Opens ↦ (Γ(T, V) : Type u)) (by simp))
    ((Scheme.Modules.restrictAppIso (p ⁻¹ᵁ (C.baseOpen : S.Opens)).ι T ⊤).hom
      ((Scheme.Modules.globalSectionsMap e.hom).hom
        ((Scheme.Modules.globalSectionsPullback C.sourceIso.hom
          (C.affineAlgebra.twistAlgebra n)).hom x)))

/-- The restriction of a relatively presented projective-spectrum morphism to one of its
affine base charts is separated. -/
theorem isSeparated_restrict (C : RelativeProjAffineChartAt p A s) :
    IsSeparated (p ∣_ (C.baseOpen : S.Opens)) := sorry

end RelativeProjAffineChartAt

/-- A presentation of a scheme morphism as a relative projective spectrum, including its graded
algebra, twists, and compatible affine-local projective-spectrum models. -/
@[stacks 01O2 "relative projective-spectrum presentation"]
structure RelativeProjPresentation (p : X ⟶ S) where
  /-- The graded algebra sheaf represented by the relative projective spectrum. -/
  algebra : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u}
    (AlgebraicGeometry.Scheme.schemeCommRingSheaf S)
  /-- Every integer-graded piece of the algebra is quasi-coherent. -/
  algebra_isQuasicoherent : ∀ d : ℤ, (algebra.obj d).IsQuasicoherent
  /-- The integral graded algebra of twists, including its unit and multiplication. -/
  twistAlgebra : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf
  /-- Every twist is quasi-coherent. -/
  twist_isQuasicoherent : ∀ d : ℤ, (twistAlgebra d).IsQuasicoherent
  /-- The degree-zero twist is the structure sheaf of the source scheme. -/
  twist_zero : twistAlgebra 0 ≅ SheafOfModules.unit X.ringCatSheaf
  /-- The degree-zero comparison identifies the graded unit with the structure-sheaf unit. -/
  twist_zero_one : ∀ U : X.Opensᵒᵖ,
    (twist_zero.hom.val.app U).hom (twistAlgebra.one U) =
      ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv (𝟙 _)).1 U
  /-- The global section map in each nonnegative degree. -/
  psi : ∀ n : ℕ, algebra.obj (n : ℤ) ⟶
    (Scheme.Modules.pushforward p).obj (twistAlgebra (n : ℤ))
  /-- The global section map preserves the unit. -/
  psi_one : ∀ U : S.Opens,
    ((psi 0).val.app (Opposite.op U)).hom (algebra.one (Opposite.op U)) =
      twistAlgebra.one (Opposite.op (p ⁻¹ᵁ U))
  /-- The global section map preserves homogeneous multiplication. -/
  psi_mul : ∀ (U : S.Opens) (i j : ℕ)
      (x : Γ(algebra (i : ℤ), U)) (y : Γ(algebra (j : ℤ), U)),
    ((psi (i + j)).val.app (Opposite.op U)).hom
        (algebra.mul (Opposite.op U) (i : ℤ) (j : ℤ) x y) =
      twistAlgebra.mul (Opposite.op (p ⁻¹ᵁ U)) (i : ℤ) (j : ℤ)
        (((psi i).val.app (Opposite.op U)).hom x)
        (((psi j).val.app (Opposite.op U)).hom y)
  /-- Compatible affine-local projective-spectrum models around every point of the base. -/
  affineChart : ∀ s : S, RelativeProjAffineChartAt p algebra s
  /-- The comparison with the canonical Serre twists on each affine chart. Together with
  the section diagram and the algebra laws below, this is the comparison in Stacks 01NR. -/
  twist_affine : ∀ (s : S) (n : ℤ),
    (Scheme.Modules.pullback (affineChart s).sourceIso.hom).obj
      ((affineChart s).affineAlgebra.twistAlgebra n) ≅
      Scheme.Modules.restrict (twistAlgebra n)
        (p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι
  /-- The single global map agrees on every chart with the canonical section `a/1`. -/
  twist_affine_psi : ∀ (s : S) (n : ℕ)
      (x : Γ(algebra (n : ℤ), ((affineChart s).baseOpen : S.Opens))),
    ((psi n).val.app (Opposite.op ((affineChart s).baseOpen : S.Opens))).hom x =
      (affineChart s).sectionComparison (twistAlgebra (n : ℤ)) (n : ℤ) (twist_affine s n)
        ((affineChart s).affineAlgebra.degreeSection n
          ((affineChart s).degreePieceSectionsIso n x))
  /-- The affine comparison preserves the degree-zero unit. -/
  twist_affine_one : ∀ (s : S)
      (V : ((p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).toScheme.Opens)ᵒᵖ),
    ((twist_affine s 0).hom.val.app V).hom
        (Scheme.Modules.GradedAlgebra.pullbackOne (affineChart s).sourceIso.hom
          (affineChart s).affineAlgebra.twistAlgebra V) =
      (Scheme.Modules.restrictAppIso
          (p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι (twistAlgebra 0) V.unop).inv
        (twistAlgebra.one (Opposite.op
          (((p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι) ''ᵁ V.unop)))
  /-- The affine comparisons preserve multiplication in all integer degrees, including
  negative degrees. Separate degreewise isomorphisms do not suffice. -/
  twist_affine_mul : ∀ (s : S)
      (V : ((p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
      (x : Γ((Scheme.Modules.pullback (affineChart s).sourceIso.hom).obj
        ((affineChart s).affineAlgebra.twistAlgebra a), V.unop))
      (y : Γ((Scheme.Modules.pullback (affineChart s).sourceIso.hom).obj
        ((affineChart s).affineAlgebra.twistAlgebra b), V.unop)),
    ((twist_affine s (a + b)).hom.val.app V).hom
        (Scheme.Modules.GradedAlgebra.pullbackMul (affineChart s).sourceIso.hom
          (affineChart s).affineAlgebra.twistAlgebra V a b x y) =
      (Scheme.Modules.restrictAppIso
          (p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι (twistAlgebra (a + b)) V.unop).inv
        (twistAlgebra.mul (Opposite.op
            (((p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι) ''ᵁ V.unop)) a b
          ((Scheme.Modules.restrictAppIso
              (p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι (twistAlgebra a) V.unop).hom
            (((twist_affine s a).hom.val.app V).hom x))
          ((Scheme.Modules.restrictAppIso
              (p ⁻¹ᵁ ((affineChart s).baseOpen : S.Opens)).ι (twistAlgebra b) V.unop).hom
            (((twist_affine s b).hom.val.app V).hom y)))

namespace RelativeProjPresentation

/-- The Serre twist in degree `n`, retaining the scheme-module interface. The algebra of
these modules is stored in `twistAlgebra`. -/
def twist (P : RelativeProjPresentation p) (n : ℤ) : X.Modules := P.twistAlgebra.obj n

/-- Sectionwise multiplication of the twists, owned by the integral graded algebra. -/
abbrev twistMul (P : RelativeProjPresentation p) := P.twistAlgebra.mul

/-- The nonnegative degree pieces of the graded algebra in a relative projective-spectrum
presentation. -/
@[stacks 01O2 "nonnegative degree piece of a relative projective-spectrum presentation"]
def degreePiece (P : RelativeProjPresentation p) (d : ℕ) : S.Modules :=
  P.algebra.obj (Int.ofNat d)

/-- Every nonnegative degree piece of a relative projective-spectrum presentation is
quasi-coherent. -/
@[stacks 01O2 "quasi-coherence of relative projective-spectrum degree pieces"]
theorem degreePiece_isQuasicoherent (P : RelativeProjPresentation p) (d : ℕ) :
    (P.degreePiece d).IsQuasicoherent :=
  P.algebra_isQuasicoherent (Int.ofNat d)

/-- The affine base charts in a relative projective-spectrum presentation cover the base
scheme. -/
theorem iSup_affineChart_eq_top (P : RelativeProjPresentation p) :
    ⨆ s : S, ((P.affineChart s).baseOpen : S.Opens) = ⊤ := sorry

/-- A morphism admitting a relative projective-spectrum presentation is separated. -/
@[stacks 01O2 "relative projective spectra are separated"]
theorem isSeparated (P : RelativeProjPresentation p) :
    IsSeparated p := sorry

/-- Affine source opens refined by the actual target presentation charts. No chart is
chosen from an existence assertion; all pairs satisfying the landing condition are used. -/
structure BaseChangeChart {Y : Scheme.{u}} (P : RelativeProjPresentation p) (g : Y ⟶ S) where
  sourceOpen : Y.affineOpens
  targetPoint : S
  lands : (sourceOpen : Y.Opens) ≤ g ⁻¹ᵁ ((P.affineChart targetPoint).baseOpen : S.Opens)

namespace BaseChangeChart

variable {Y : Scheme.{u}} (P : RelativeProjPresentation p) (g : Y ⟶ S)

/-- Each refined test is the actual open inclusion followed by the base morphism. -/
def testMap (i : P.BaseChangeChart g) : (i.sourceOpen : Y.Opens).toScheme ⟶ S :=
  (i.sourceOpen : Y.Opens).ι ≫ g

/-- The landing inequality required by the displayed symmetric comparison. -/
theorem testMap_lands (i : P.BaseChangeChart g) :
    ⊤ ≤ i.testMap P g ⁻¹ᵁ ((P.affineChart i.targetPoint).baseOpen : S.Opens) := by
  intro x _
  exact i.lands x.property

/-- The refinement covers the source, even when the base morphism is not affine. -/
theorem exists_mem (y : Y) :
    ∃ i : P.BaseChangeChart g, y ∈ (i.sourceOpen : Y.Opens) := by
  have hy : y ∈ g ⁻¹ᵁ ((P.affineChart (g y)).baseOpen : S.Opens) :=
    (P.affineChart (g y)).mem_baseOpen
  obtain ⟨U, hU, hyU, hle⟩ := exists_isAffineOpen_mem_and_subset hy
  exact ⟨⟨⟨U, hU⟩, g y, hle⟩, hyU⟩

/-- Common refinements use affine opens inside the actual intersection; the two target
points need not coincide. -/
theorem exists_common_refinement (i j : P.BaseChangeChart g) (y : Y)
    (hi : y ∈ (i.sourceOpen : Y.Opens)) (hj : y ∈ (j.sourceOpen : Y.Opens)) :
    ∃ W : Y.affineOpens, y ∈ (W : Y.Opens) ∧
      (W : Y.Opens) ≤ (i.sourceOpen : Y.Opens) ∧
      (W : Y.Opens) ≤ (j.sourceOpen : Y.Opens) := by
  obtain ⟨W, hW, hyW, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (i.sourceOpen : Y.Opens) ⊓ (j.sourceOpen : Y.Opens) from ⟨hi, hj⟩)
  exact ⟨⟨W, hW⟩, hyW, fun _ hx ↦ (hle hx).1, fun _ hx ↦ (hle hx).2⟩

end BaseChangeChart

end RelativeProjPresentation

end AlgebraicGeometry.Scheme.Hom

/-! The regular module may be graded using an arbitrary scalar ring. The following
comparison preserves the underlying localized fractions while changing to the
canonical integer-scalar regular grading. -/

universe v

namespace AlgebraicGeometry.Proj.AssociatedModule.RegularScalarComparison

open Opposite SheafOfModules.RingedSite
variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒢 : ℕ → Submodule R A) [GradedAlgebra 𝒢]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
/-- Changing the auxiliary scalar ring does not change the homogeneous fractions.
This compares every integer shift, including negative twists. -/
theorem localization_eq (n : ℤ) (P : Submonoid A) :
    Proj.AssociatedModule.localization 𝒢
        (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) P =
      Proj.AssociatedModule.localization 𝒢
        (Proj.AssociatedModule.GradedMap.regularShift
          (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) P := by
  ext z
  constructor <;> rintro ⟨i, m, t, ht, hz⟩
  · refine ⟨i, ⟨m.1, ?_⟩, t, ht, hz⟩
    by_cases hi : 0 ≤ (i : ℤ) + n <;>
      simpa [Proj.AssociatedModule.GradedMap.regularShift,
        GradedModule.shiftGrading, DirectSum.Decomposition.natToIntGrading,
        Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading, hi] using m.2
  · refine ⟨i, ⟨m.1, ?_⟩, t, ht, hz⟩
    by_cases hi : 0 ≤ (i : ℤ) + n <;>
      simpa [Proj.AssociatedModule.GradedMap.regularShift,
        GradedModule.shiftGrading, DirectSum.Decomposition.natToIntGrading,
        Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading, hi] using m.2

/-- The identity on ordinary localized fractions, with the generic twist's grading. -/
def atPointHom (n : ℤ) (x : Proj 𝒢)
    (z : Proj.AssociatedModule.atPoint 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) x) :
    Proj.AssociatedModule.atPoint 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) x :=
  ⟨z.1, by
    change z.1 ∈ Proj.AssociatedModule.localization 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) _
    rw [← localization_eq 𝒢 n]
    exact z.2⟩

set_option maxHeartbeats 800000 in
/-- The same local homogeneous representative works after changing auxiliary scalars. -/
theorem hom_locallyRepresentable (n : ℤ) (U : (Proj 𝒢).Opens)
    (s : Proj.AssociatedModule.sections 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) U) :
    Proj.AssociatedModule.IsLocallyRepresentable 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) U
      (fun x ↦ atPointHom 𝒢 n x.1 (s.1 x)) := by
  intro x
  obtain ⟨d, f, hd, hU, z, hxf, hz⟩ := s.2 x
  refine ⟨d, f, hd, hU, ⟨z.1, ?_⟩, hxf, ?_⟩
  · change z.1 ∈ Proj.AssociatedModule.localization 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n)
      (Submonoid.powers (f : A))
    rw [← localization_eq 𝒢 n]
    exact z.2
  · intro y
    apply Subtype.ext
    have h := congrArg Subtype.val (hz y)
    exact h

set_option maxHeartbeats 800000 in
/-- The comparison is the identity on the underlying fraction at every point. -/
def hom (n : ℤ) :
    Proj.AssociatedModule.twistingSheaf 𝒢 n ⟶ (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) n where
  val :=
    { app := fun U ↦ by
        let M := (Proj.AssociatedModule.twistingSheaf 𝒢 n).val.obj U
        let N := ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) n).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒢).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := fun s ↦ ⟨fun x ↦ atPointHom 𝒢 n x.1 (s.1 x),
              hom_locallyRepresentable 𝒢 n U.unop s⟩
            map_add' := by
              intro s t
              apply Subtype.ext
              funext x
              apply Subtype.ext
              rfl
            map_smul' := by
              intro r s
              apply Subtype.ext
              funext x
              apply Subtype.ext
              rfl }
      naturality := by
        intro U V i
        ext s
        apply Subtype.ext
        funext x
        apply Subtype.ext
        rfl }

/-- The integer twist comparison preserves the unit fraction. -/
theorem hom_one (U : ((Proj 𝒢).Opens)ᵒᵖ) :
    ((hom 𝒢 0).val.app U).hom
        ((Proj.AssociatedModule.CanonicalAlgebra.algebra 𝒢).one U) =
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢)).one U := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  rfl

/-- The integer twist comparison preserves localized multiplication, including negative degrees. -/
theorem hom_mul (U : ((Proj 𝒢).Opens)ᵒᵖ) (a b : ℤ)
    (x : Γ(Proj.AssociatedModule.twistingSheaf 𝒢 a, U.unop))
    (y : Γ(Proj.AssociatedModule.twistingSheaf 𝒢 b, U.unop)) :
    ((hom 𝒢 (a + b)).val.app U).hom
        ((Proj.AssociatedModule.CanonicalAlgebra.algebra 𝒢).mul U a b x y) =
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢)).mul U a b
        (((hom 𝒢 a).val.app U).hom x)
        (((hom 𝒢 b).val.app U).hom y) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  rfl

/-- The identity on ordinary fractions, with the original scalar grading. -/
def atPointInv (n : ℤ) (x : Proj 𝒢)
    (z : Proj.AssociatedModule.atPoint 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) x) :
    Proj.AssociatedModule.atPoint 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) x :=
  ⟨z.1, by
    change z.1 ∈ Proj.AssociatedModule.localization 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) _
    rw [localization_eq 𝒢 n]
    exact z.2⟩

set_option maxHeartbeats 800000 in
/-- The same-fraction inverse also preserves local homogeneous representatives. -/
theorem inv_locallyRepresentable (n : ℤ) (U : (Proj 𝒢).Opens)
    (s : Proj.AssociatedModule.sections 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift
        (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading 𝒢) n) U) :
    Proj.AssociatedModule.IsLocallyRepresentable 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n) U
      (fun x ↦ atPointInv 𝒢 n x.1 (s.1 x)) := by
  intro x
  obtain ⟨d, f, hd, hU, z, hxf, hz⟩ := s.2 x
  refine ⟨d, f, hd, hU, ⟨z.1, ?_⟩, hxf, ?_⟩
  · change z.1 ∈ Proj.AssociatedModule.localization 𝒢
      (Proj.AssociatedModule.GradedMap.regularShift 𝒢 n)
      (Submonoid.powers (f : A))
    rw [localization_eq 𝒢 n]
    exact z.2
  · intro y
    apply Subtype.ext
    have h := congrArg Subtype.val (hz y)
    exact h

set_option maxHeartbeats 800000 in
/-- The inverse comparison is explicitly the identity on ordinary localized fractions. -/
def inv (n : ℤ) :
    (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) n ⟶ Proj.AssociatedModule.twistingSheaf 𝒢 n where
  val :=
    { app := fun U ↦ by
        let M := ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) n).val.obj U
        let N := (Proj.AssociatedModule.twistingSheaf 𝒢 n).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒢).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := fun s ↦ ⟨fun x ↦ atPointInv 𝒢 n x.1 (s.1 x),
              inv_locallyRepresentable 𝒢 n U.unop s⟩
            map_add' := by
              intro s t
              apply Subtype.ext
              funext x
              apply Subtype.ext
              rfl
            map_smul' := by
              intro r s
              apply Subtype.ext
              funext x
              apply Subtype.ext
              rfl }
      naturality := by
        intro U V i
        ext s
        apply Subtype.ext
        funext x
        apply Subtype.ext
        rfl }

/-- The scalar comparison has explicit same-fraction maps in both directions. -/
def iso (n : ℤ) :
    Proj.AssociatedModule.twistingSheaf 𝒢 n ≅ (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) n where
  hom := hom 𝒢 n
  inv := inv 𝒢 n
  hom_inv_id := by
    ext U s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rfl
  inv_hom_id := by
    ext U s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rfl

/-- Invertibility follows from the explicit inverse, without an admitted existence theorem. -/
theorem hom_isIso (n : ℤ) : IsIso (hom 𝒢 n) :=
  (iso 𝒢 n).isIso_hom

/-- Degree zero is compared with the structure sheaf through the specified
same-fraction map and the existing scalar-graded unit comparison. -/
def unitIso :
    (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢) 0 ≅ SheafOfModules.unit (Proj 𝒢).ringCatSheaf :=
  (iso 𝒢 0).symm ≪≫
    (Proj.AssociatedModule.CanonicalAlgebra.unitIso 𝒢).symm

set_option synthInstance.maxHeartbeats 200000 in
/-- The canonical algebra of integral twists is quasi-coherent. -/
theorem isQuasicoherent :
    ∀ d : ℤ, (((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢)) d).IsQuasicoherent := by
  intro d
  obtain ⟨q⟩ :=
    (Proj.AssociatedModule.CanonicalAlgebra.algebra_isQuasicoherent 𝒢 d).nonempty_quasicoherentData
  exact ⟨⟨SheafOfModules.QuasicoherentData.ofIsIso.{u, u, u, u}
    (iso 𝒢 d).hom q⟩⟩

/-- The degree-zero comparison identifies the canonical unit section. -/
theorem unitIso_one :
    ∀ U : (Proj 𝒢).Opensᵒᵖ,
    ((unitIso 𝒢).hom.val.app U).hom (((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢)).one U) =
      ((SheafOfModules.unit (Proj 𝒢).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U := by
  intro U
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let t := ((inv 𝒢 0).val.app U).hom (((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing 𝒢)).one U)
  change (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization 𝒢 _ (t.1 x)).val = _
  exact (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization_val
    𝒢 _ (t.1 x)).trans (by
      change (1 : LocalizedModule x.1.asHomogeneousIdeal.toIdeal.primeCompl A) =
        (1 : HomogeneousLocalization 𝒢 x.1.asHomogeneousIdeal.toIdeal.primeCompl).val
      exact HomogeneousLocalization.val_one.symm)

end AlgebraicGeometry.Proj.AssociatedModule.RegularScalarComparison
