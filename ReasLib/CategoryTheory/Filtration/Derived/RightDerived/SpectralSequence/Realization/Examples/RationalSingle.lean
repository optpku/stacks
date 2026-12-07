module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.OfResolution
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Construction
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Grothendieck
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The rational one-term filtered realization

This example gives the filtered complex consisting of `ℚ` in degree zero, with one
nonzero filtration quotient.  Its resolution and associated spectral sequence are
explicit: the resolution is the identity and the sequence is the concrete
`associatedFromZero` construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization.Examples.RationalSingle

-- Use the same standard localization for the source, target, and derived unit.
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
  ModuleCat.hasDerivedCategory ℚ

abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

def boundFiltration {X : ModuleCat.{0} ℚ} (b : ℤ) : DecreasingFiltration X where
  toFun i := if (OrderDual.toDual b) ≤ i then ⊤ else ⊥
  monotone' := by
    intro i j hij
    dsimp
    by_cases hi : (OrderDual.toDual b) ≤ i
    · have hj : (OrderDual.toDual b) ≤ j := hi.trans hij
      simp [hi, hj]
    · simp [hi]

@[simp] theorem boundFiltration_stage {X : ModuleCat.{0} ℚ} (b p : ℤ) :
    (boundFiltration (X := X) b).stage p = if p ≤ b then ⊤ else ⊥ := rfl

abbrev Z : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 0 → ℚ)

def zeroFiltration {X : ModuleCat.{0} ℚ} : DecreasingFiltration X where
  toFun _ := ⊥
  monotone' := by intro i j hij; exact le_rfl

def rationalTermZero : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  DecreasingFilteredObject.ofFiltration _ Z (zeroFiltration (X := Z))

def singleTerm (n : ℤ) : DecreasingFilteredObject (ModuleCat.{0} ℚ) :=
  if n = 0 then
    DecreasingFilteredObject.ofFiltration _ Q (boundFiltration 0)
  else rationalTermZero

def singleDifferential (i j : ℤ) : singleTerm i ⟶ singleTerm j := 0

theorem singleDifferential_shape (i j : ℤ) (_h : ¬(ComplexShape.up ℤ).Rel i j) :
    singleDifferential i j = 0 := rfl

theorem singleDifferential_comp (i j k : ℤ) (_hij : (ComplexShape.up ℤ).Rel i j)
    (_hjk : (ComplexShape.up ℤ).Rel j k) :
    singleDifferential i j ≫ singleDifferential j k = 0 := by simp [singleDifferential]

def rationalSingle : FilteredComplex (ModuleCat.{0} ℚ) where
  X := singleTerm
  d := singleDifferential
  shape := singleDifferential_shape
  d_comp_d' := singleDifferential_comp

theorem rationalSingle_filtration_shape :
    (rationalSingle.X 0).filtration.stage 0 = ⊤ ∧
    (rationalSingle.X 0).filtration.stage 1 = ⊥ := by
  exact ⟨rfl, rfl⟩

private theorem rationalModule_injective (V : ModuleCat.{0} ℚ) : Injective V where
  factors g f hf := by
    obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp s), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp s).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]

theorem rationalSingle_termwiseInjective : rationalSingle.IsTermwiseInjective where
  underlying _ := rationalModule_injective _
  stage _ _ := rationalModule_injective _
  quotient _ _ := rationalModule_injective _
  subquotient _ _ := rationalModule_injective _

private theorem rationalSingle_view_boundedBelow
    (G : DecreasingFilteredObject (ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ)
    [G.PreservesZeroMorphisms] :
    CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (up ℤ)).obj rationalSingle) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  change IsZero (G.obj (singleTerm n))
  apply G.map_isZero
  have h0 : n ≠ 0 := by omega
  have hz : IsZero ((singleTerm n).obj) := by
    simp only [singleTerm, if_neg h0]
    exact ModuleCat.isZero_of_subsingleton Z
  rw [IsZero.iff_id_eq_zero]
  apply DecreasingFilteredObject.Hom.ext
  exact hz.eq_of_src _ _

theorem rationalSingle_kInjective : rationalSingle.IsKInjective := by
  letI (V : ModuleCat.{0} ℚ) : Injective V := rationalModule_injective V
  constructor
  · letI := rationalSingle_view_boundedBelow DecreasingFilteredObject.forget
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p
    letI := rationalSingle_view_boundedBelow (DecreasingFilteredObject.Stage.functor p)
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p
    letI := rationalSingle_view_boundedBelow (DecreasingFilteredObject.quotientFunctor p)
    exact CochainComplex.isKInjective_of_injective _ 0
  · intro p q hpq
    letI := rationalSingle_view_boundedBelow (DecreasingFilteredObject.Stage.functor p)
    have hbound : (rationalSingle.subquotient hpq).IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro n hn
      let π : (rationalSingle.stage p).X n ⟶ (rationalSingle.subquotient hpq).X n :=
        (cokernel.π (rationalSingle.stageComparison hpq)).f n
      have hπ : Epi π := by
        change Epi ((cokernel.π (rationalSingle.stageComparison hpq)).f n)
        infer_instance
      exact @IsZero.of_epi (ModuleCat.{0} ℚ) _ _ _ _ π hπ
        ((rationalSingle.stage p).isZero_of_isStrictlyGE 0 n hn)
    letI := hbound
    exact CochainComplex.isKInjective_of_injective _ 0

theorem rationalSingle_quasiIso : FilteredComplex.IsQuasiIso (𝟙 rationalSingle) := by
  constructor
  · change QuasiIso (FilteredComplex.underlyingFunctor.map (𝟙 rationalSingle))
    rw [Functor.map_id]
    infer_instance
  · intro p
    change QuasiIso ((FilteredComplex.Stage.functor p).map (𝟙 rationalSingle))
    rw [Functor.map_id]
    infer_instance
  · intro p
    change QuasiIso ((FilteredComplex.quotientFunctor p).map (𝟙 rationalSingle))
    rw [Functor.map_id]
    infer_instance
  · intro p q hpq
    change QuasiIso ((FilteredComplex.subquotientFunctor hpq).map (𝟙 rationalSingle))
    rw [Functor.map_id]
    infer_instance

def rationalSingleResolution : KInjectiveResolution rationalSingle where
  complex := rationalSingle
  ι := 𝟙 rationalSingle
  termwiseInjective := rationalSingle_termwiseInjective
  kInjective := rationalSingle_kInjective
  quasiIso := rationalSingle_quasiIso

@[simp] theorem rationalSingleResolution_complex :
    rationalSingleResolution.complex = rationalSingle := rfl

abbrev identity : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := 𝟭 (ModuleCat.{0} ℚ)

def rationalSingleAssociated :
    FilteredComplex.AssociatedSpectralSequence
      (FilteredComplex.RightDerived.model identity rationalSingleResolution) :=
  FilteredComplex.ExplicitSpectralSequence.associatedFromZero
    (FilteredComplex.RightDerived.model identity rationalSingleResolution)

def rationalSingleRealization :
    FilteredComplex.RightDerived.SpectralSequence.Realization identity rationalSingle :=
  FilteredComplex.RightDerived.SpectralSequence.Realization.ofCanonicalResolution
    identity rationalSingleResolution rationalSingleAssociated

@[simp] theorem rationalSingleRealization_resolution :
    rationalSingleRealization.resolution = rationalSingleResolution := rfl

@[simp] theorem rationalSingleRealization_associated :
    rationalSingleRealization.associated = rationalSingleAssociated := rfl

@[simp] theorem rationalSingleRealization_pageOneIso (p q : ℤ) :
    rationalSingleRealization.pageOneIso p q =
      rationalSingleAssociated.association.pageOneIso p q ≪≫
        (Model.Comparison.ofResolution identity rationalSingleResolution).gradedPieceIso p (p + q) := rfl

@[simp] theorem rationalSingleRealization_targetIso (n : ℤ) :
    rationalSingleRealization.targetIso n =
      (Model.Comparison.ofResolution identity rationalSingleResolution).underlyingIso n := rfl

/-- Every page is the actual representative quotient, rather than an object selected
from the existence theorem for associated spectral sequences. -/
theorem rationalSingleRealization_page (r : ℕ) (p q : ℤ) :
    (rationalSingleRealization.sequence.page r).X (p, q) =
      FilteredComplex.Page.Representative.quotient
        (FilteredComplex.RightDerived.model identity rationalSingleResolution) r (p + q) p := by
  change FilteredComplex.Page.Representative.quotient
    (FilteredComplex.RightDerived.model identity rationalSingleResolution)
      (Int.toNat (r : ℤ)) (p + q) p = _
  rw [Int.toNat_natCast]

set_option backward.isDefEq.respectTransparency false in
/-- For the identity resolution the abutment map is exactly the derived unit. -/
theorem rationalSingleRealization_targetIso_hom (n : ℤ) :
    (rationalSingleRealization.targetIso n).hom =
      cochainUnitHomology identity rationalSingle.underlying n := by
  have h := rationalSingleRealization.comparison.underlying_normalization n
  change _ ≫ cochainCohomologyMap identity
    (FilteredComplex.underlyingMap (𝟙 rationalSingle)) n = _ at h
  rw [FilteredComplex.underlyingMap_id] at h
  simpa only [rationalSingleRealization_resolution, rationalSingleResolution_complex,
    FilteredComplex.RightDerived.SpectralSequence.Realization.targetIso,
    FilteredComplex.RightDerived.SpectralSequence.Realization.filtered,
    cochainCohomologyMap, Functor.map_id, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
/-- For the identity resolution the first-page map is the representative-class map,
the actual cokernel evaluation, and the derived unit, in that order. -/
theorem rationalSingleRealization_pageOneIso_hom (p q : ℤ) :
    (rationalSingleRealization.pageOneIso p q).hom =
      (rationalSingleAssociated.association.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap
          (Model.gradedPieceEvaluation identity rationalSingle p) (p + q) ≫
        cochainUnitHomology identity (rationalSingle.gradedPiece p) (p + q) := by
  have h := FilteredComplex.RightDerived.SpectralSequence.Realization.pageOneIso_normalization
    identity rationalSingleRealization p q
  change _ ≫ cochainCohomologyMap identity
    ((FilteredComplex.gradedPieceFunctor p).map (𝟙 rationalSingle)) (p + q) = _ at h
  rw [Functor.map_id] at h
  simpa only [rationalSingleRealization_resolution, rationalSingleResolution_complex,
    FilteredComplex.RightDerived.SpectralSequence.Realization.association,
    rationalSingleRealization_associated,
    cochainCohomologyMap, Functor.map_id, Category.comp_id] using h

/-- The usual identification of the cohomology of the one-term complex with `ℚ`.
The maps are the ordinary cycle inclusion and homology projection. -/
def rationalSingleUnderlyingHomologyIso : rationalSingle.underlying.homology 0 ≅ Q :=
  (rationalSingle.underlying.isoHomologyπ (-1) 0 (by simp) rfl).symm ≪≫
    rationalSingle.underlying.iCyclesIso 0 1 (by simp) rfl

/-- The successor stage in the sole nonzero term is zero. -/
theorem rationalSingle_succInclusion_zero :
    (rationalSingle.X 0).succInclusion 0 = 0 := by
  apply (cancel_mono ((rationalSingle.X 0).filtration.stage 0).arrow).1
  rw [DecreasingFiltration.succInclusion_arrow, zero_comp]
  exact Subobject.bot_arrow

/-- The standard quotient `F⁰ℚ/F¹ℚ` is `ℚ`, with its positive quotient comparison. -/
def rationalSingleGradedTermIso : (rationalSingle.gradedPiece 0).X 0 ≅ Q :=
  cokernelIsoOfEq rationalSingle_succInclusion_zero ≪≫
    cokernelZeroIsoTarget ≪≫ (Subobject.underlyingIso (𝟙 Q))

theorem rationalSingle_gradedPiece_d (p i j : ℤ) :
    (rationalSingle.gradedPiece p).d i j = 0 := by
  change ((DecreasingFilteredObject.associatedGradedFunctor ⋙ GradedObject.eval p).map
    (0 : singleTerm i ⟶ singleTerm j)) = 0
  exact (DecreasingFilteredObject.associatedGradedFunctor ⋙ GradedObject.eval p :
    DecreasingFilteredObject (ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ).map_zero (singleTerm i) (singleTerm j)

/-- The standard degree-zero cohomology of the sole nonzero graded piece. -/
def rationalSingleGradedHomologyIso : (rationalSingle.gradedPiece 0).homology 0 ≅ Q :=
  ((rationalSingle.gradedPiece 0).isoHomologyπ (-1) 0 (by simp)
      (rationalSingle_gradedPiece_d 0 (-1) 0)).symm ≪≫
    (rationalSingle.gradedPiece 0).iCyclesIso 0 1 (by simp)
      (rationalSingle_gradedPiece_d 0 0 1) ≪≫ rationalSingleGradedTermIso

/-- The identity functor's ordinary evaluation, with identity component maps. -/
def identityEvaluationIso (I : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    (identity.mapHomologicalComplex (up ℤ)).obj I ≅ I :=
  (Functor.mapHomologicalComplexIdIso (ModuleCat.{0} ℚ) (up ℤ)).app I

set_option backward.isDefEq.respectTransparency false in
/-- Invert only the specified derived unit on a K-injective complex. -/
def identityUnitIso (I : CochainComplex (ModuleCat.{0} ℚ) ℤ) [I.IsKInjective] (n : ℤ) :
    ((identity.mapHomologicalComplex (up ℤ)).obj I).homology n ≅
      cochainCohomology identity I n := by
  letI : IsIso (cochainUnitHomology identity I n) := cochainUnitHomology_isIso identity I n
  exact asIso (cochainUnitHomology identity I n)

/-- The standard comparison from `ℚ` to the derived cohomology of the graded piece. -/
def standardGradedComparison : Q ≅ cochainCohomology identity (rationalSingle.gradedPiece 0) 0 := by
  letI := rationalSingle_kInjective
  letI := FilteredComplex.IsKInjective.gradedPiece rationalSingle 0
  exact rationalSingleGradedHomologyIso.symm ≪≫
    HomologicalComplex.homologyMapIso (identityEvaluationIso (rationalSingle.gradedPiece 0)).symm 0 ≪≫
    identityUnitIso (rationalSingle.gradedPiece 0) 0

/-- The standard comparison from `ℚ` to the derived cohomology of `ℚ[0]`. -/
def standardTargetComparison : Q ≅ cochainCohomology identity rationalSingle.underlying 0 := by
  letI := rationalSingle_kInjective
  exact rationalSingleUnderlyingHomologyIso.symm ≪≫
    HomologicalComplex.homologyMapIso (identityEvaluationIso rationalSingle.underlying).symm 0 ≪≫
    identityUnitIso rationalSingle.underlying 0

/-- The nonzero first-page term in the ordinary positive quotient coordinates. -/
def pageOneToQ : (rationalSingleRealization.sequence.page 1).X (0, 0) ≅ Q := by
  letI := rationalSingle_termwiseInjective
  exact rationalSingleAssociated.association.pageOneIso 0 0 ≪≫
    HomologicalComplex.homologyMapIso (Model.gradedPieceEvaluationIso identity rationalSingle 0) 0 ≪≫
    HomologicalComplex.homologyMapIso (identityEvaluationIso (rationalSingle.gradedPiece 0)) 0 ≪≫
    rationalSingleGradedHomologyIso

/-- The nonzero abutment term in the ordinary cohomology coordinates. -/
def targetToQ : rationalSingleRealization.filtered.underlying.homology 0 ≅ Q :=
  HomologicalComplex.homologyMapIso (identityEvaluationIso rationalSingle.underlying) 0 ≪≫
    rationalSingleUnderlyingHomologyIso

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero first-page comparison is the standard derived-unit comparison. -/
theorem pageOneIso_standard :
    rationalSingleRealization.pageOneIso 0 0 = pageOneToQ ≪≫ standardGradedComparison := by
  apply Iso.ext
  rw [rationalSingleRealization_pageOneIso_hom]
  simp only [pageOneToQ, standardGradedComparison, identityUnitIso, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, HomologicalComplex.homologyMapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc,
    Model.gradedPieceEvaluationIso_hom, ← HomologicalComplex.homologyMap_comp_assoc,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp] <;> rfl

/-- The nonzero abutment comparison is the standard derived-unit comparison. -/
theorem targetIso_standard :
    rationalSingleRealization.targetIso 0 = targetToQ ≪≫ standardTargetComparison := by
  apply Iso.ext
  rw [rationalSingleRealization_targetIso_hom]
  simp only [targetToQ, standardTargetComparison, identityUnitIso, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, HomologicalComplex.homologyMapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact ((HomologicalComplex.homologyMapIso
    (identityEvaluationIso rationalSingle.underlying) 0).hom_inv_id_assoc
      (cochainUnitHomology identity rationalSingle.underlying 0)).symm

private theorem rational_iso_hom_ne_neg {V : ModuleCat.{0} ℚ} (e : Q ≅ V) :
    e.hom ≠ -e.hom := by
  intro h
  have hid : (𝟙 Q : Q ⟶ Q) = -(𝟙 Q : Q ⟶ Q) := by
    simpa only [Preadditive.neg_comp, Iso.hom_inv_id] using
      congrArg (fun f => f ≫ e.inv) h
  have hone := congrArg (fun f : Q ⟶ Q => f (1 : ℚ)) hid
  norm_num at hone

/-- In particular the nonzero first-page comparison cannot be negated. -/
theorem pageOneIso_hom_ne_neg :
    (rationalSingleRealization.pageOneIso 0 0).hom ≠
      -(rationalSingleRealization.pageOneIso 0 0).hom := by
  intro h
  apply rational_iso_hom_ne_neg (pageOneToQ.symm ≪≫ rationalSingleRealization.pageOneIso 0 0)
  simpa only [Iso.trans_hom, Iso.symm_hom, Preadditive.comp_neg] using
    congrArg (fun f => pageOneToQ.inv ≫ f) h

/-- The nonzero abutment comparison cannot be negated either. -/
theorem targetIso_hom_ne_neg :
    (rationalSingleRealization.targetIso 0).hom ≠
      -(rationalSingleRealization.targetIso 0).hom := by
  intro h
  apply rational_iso_hom_ne_neg (targetToQ.symm ≪≫ rationalSingleRealization.targetIso 0)
  simpa only [Iso.trans_hom, Iso.symm_hom, Preadditive.comp_neg] using
    congrArg (fun f => targetToQ.inv ≫ f) h

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization.Examples.RationalSingle
