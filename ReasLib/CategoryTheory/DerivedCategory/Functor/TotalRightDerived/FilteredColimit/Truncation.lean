module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Brutal upper truncation and total-derived colimit comparisons

For cochain complexes the brutal upper truncation is the quotient retaining
exactly the degrees `i ≤ r` (Stacks 0118). In particular its canonical map has
direction `K ⟶ σ≤r K`; it is distinct from both good truncations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe wA wB uA vA uB vB

namespace CategoryTheory.Functor.RightDerived.Cochain

variable {A : Type uA} [Category.{vA} A] [Abelian A]

/-- The brutal quotient truncation retaining degrees at most `r`. -/
abbrev brutalUpper (K : CochainComplex A ℤ) (r : ℤ) : CochainComplex A ℤ :=
  K.stupidTrunc (embeddingUpIntLE r)

/-- Functorial brutal upper truncation, using mathlib's restriction/extension model. -/
abbrev brutalUpperFunctor (r : ℤ) : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  (embeddingUpIntLE r).stupidTruncFunctor A

/-- The specified identification in a retained degree. The index is computed,
not selected from an existence proof. -/
def brutalUpperXIso (K : CochainComplex A ℤ) (r i : ℤ) (hi : i ≤ r) :
    (brutalUpper K r).X i ≅ K.X i :=
  K.stupidTruncXIso (embeddingUpIntLE r)
    (show (embeddingUpIntLE r).f (r - i).toNat = i by
      simp only [embeddingUpIntLE_f]; omega)

/-- Terms strictly above the cutoff are zero. -/
theorem brutalUpper_isZero_X (K : CochainComplex A ℤ) (r i : ℤ) (hi : r < i) :
    IsZero ((brutalUpper K r).X i) := by
  apply K.isZero_stupidTrunc_X (embeddingUpIntLE r) i
  intro n
  simp only [embeddingUpIntLE_f]
  omega

private theorem stupidTrunc_d_eq (K : CochainComplex A ℤ) (r : ℤ)
    {a b : ℕ} {i j : ℤ} (hi : (embeddingUpIntLE r).f a = i)
    (hj : (embeddingUpIntLE r).f b = j) :
    (brutalUpper K r).d i j =
      (K.stupidTruncXIso (embeddingUpIntLE r) hi).hom ≫ K.d i j ≫
        (K.stupidTruncXIso (embeddingUpIntLE r) hj).inv := by
  subst i j
  simpa [brutalUpper, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso] using
    (K.restriction (embeddingUpIntLE r)).extend_d_eq (embeddingUpIntLE r)
      (i := a) (j := b) rfl rfl

/-- In retained degrees the differential is the original differential. -/
theorem brutalUpper_d (K : CochainComplex A ℤ) (r i j : ℤ)
    (hi : i ≤ r) (hj : j ≤ r) :
    (brutalUpper K r).d i j =
      (brutalUpperXIso K r i hi).hom ≫ K.d i j ≫
        (brutalUpperXIso K r j hj).inv :=
  stupidTrunc_d_eq K r
    (show (embeddingUpIntLE r).f (r - i).toNat = i by
      simp only [embeddingUpIntLE_f]; omega)
    (show (embeddingUpIntLE r).f (r - j).toNat = j by
      simp only [embeddingUpIntLE_f]; omega)

/-- The canonical projection to the brutal upper truncation: identity in
retained degrees and zero above the cutoff. -/
def upperTruncationMap (K : CochainComplex A ℤ) (r : ℤ) : K ⟶ brutalUpper K r where
  f i := if hi : i ≤ r then (brutalUpperXIso K r i hi).inv else 0
  comm' i j hij := by
    by_cases hj : j ≤ r
    · have hi : i ≤ r := by
        simp only [ComplexShape.up_Rel] at hij
        omega
      rw [dif_pos hi, dif_pos hj, brutalUpper_d K r i j hi hj]
      simp
    · exact (brutalUpper_isZero_X K r j (lt_of_not_ge hj)).eq_of_tgt _ _

@[simp]
theorem upperTruncationMap_f (K : CochainComplex A ℤ) (r i : ℤ) (hi : i ≤ r) :
    (upperTruncationMap K r).f i = (brutalUpperXIso K r i hi).inv := by
  dsimp [upperTruncationMap]
  rw [dif_pos hi]

@[simp]
theorem upperTruncationMap_f_of_gt (K : CochainComplex A ℤ) (r i : ℤ) (hi : r < i) :
    (upperTruncationMap K r).f i = 0 := by
  dsimp [upperTruncationMap]
  rw [dif_neg (by omega)]

/-- Naturality of the actual quotient projection. -/
@[reassoc]
theorem upperTruncationMap_naturality {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (r : ℤ) :
    f ≫ upperTruncationMap L r =
      upperTruncationMap K r ≫ (brutalUpperFunctor r).map f := by
  ext i
  by_cases hi : i ≤ r
  · simp only [HomologicalComplex.comp_f, upperTruncationMap_f _ r i hi]
    apply (cancel_mono (brutalUpperXIso L r i hi).hom).mp
    simp only [Category.assoc]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, brutalUpperXIso, brutalUpperFunctor,
      Embedding.stupidTruncFunctor_map] using
      (congrArg (fun g => (brutalUpperXIso K r i hi).inv ≫ g)
        (HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f
          (embeddingUpIntLE r)
          (show (embeddingUpIntLE r).f (r - i).toNat = i by
            simp only [embeddingUpIntLE_f]; omega))).symm
  · exact (brutalUpper_isZero_X L r i (lt_of_not_ge hi)).eq_of_tgt _ _

/-- The quotient projections form a natural transformation. -/
def upperTruncationNatTrans (r : ℤ) :
    𝟭 (CochainComplex A ℤ) ⟶ brutalUpperFunctor r where
  app K := upperTruncationMap K r
  naturality _ _ f := upperTruncationMap_naturality f r

/-- Evaluation in a retained degree identifies truncated evaluation with evaluation. -/
def brutalUpperCompEvalIso (r i : ℤ) (hi : i ≤ r) :
    brutalUpperFunctor (A := A) r ⋙ HomologicalComplex.eval A (up ℤ) i ≅
      HomologicalComplex.eval A (up ℤ) i :=
  NatIso.ofComponents (fun K => brutalUpperXIso K r i hi) (fun f => by
    exact HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f
      (embeddingUpIntLE r) _)

/-- Brutal upper truncation preserves colimits of any shape, without exactness
or a bound on the source diagram. -/
theorem brutalUpper_preservesColimitsOfShape (J : Type*) [Category J] [HasColimitsOfShape J A] (r : ℤ) :
    PreservesColimitsOfShape J (brutalUpperFunctor (A := A) r) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  by_cases hi : i ≤ r
  · exact preservesColimitsOfShape_of_natIso (brutalUpperCompEvalIso r i hi).symm
  · apply Functor.preservesColimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    intro K
    exact brutalUpper_isZero_X K r i (lt_of_not_ge hi)

/-- The projection is a quasi-isomorphism in the strict retained range. -/
theorem upperTruncationMap_quasiIsoAt (K : CochainComplex A ℤ) (r p : ℤ)
    (hpr : p + 1 ≤ r) : QuasiIsoAt (upperTruncationMap K r) p := by
  have h (i : ℤ) (hi : i ≤ r) : IsIso ((upperTruncationMap K r).f i) := by
    rw [upperTruncationMap_f K r i hi]
    infer_instance
  rw [quasiIsoAt_iff]
  let f := (HomologicalComplex.shortComplexFunctor A (up ℤ) p).map
    (upperTruncationMap K r)
  have hp : (up ℤ).prev p = p - 1 := (up ℤ).prev_eq' (by simp)
  have hn : (up ℤ).next p = p + 1 := (up ℤ).next_eq' (by simp)
  haveI : IsIso f.τ₁ := by
    change IsIso ((upperTruncationMap K r).f ((up ℤ).prev p))
    rw [hp]
    exact h (p - 1) (by omega)
  haveI : IsIso f.τ₂ := h p (by omega)
  haveI : IsIso f.τ₃ := by
    change IsIso ((upperTruncationMap K r).f ((up ℤ).next p))
    rw [hn]
    exact h (p + 1) hpr
  haveI : IsIso f := ShortComplex.isIso_of_isIso f
  infer_instance

/-- Ordinary cohomology also uses the very same specified projection. -/
def fixedDegreeCohomologyIso (K : CochainComplex A ℤ) (r p : ℤ)
    (hpr : p + 1 ≤ r) : K.homology p ≅ (brutalUpper K r).homology p := by
  letI := upperTruncationMap_quasiIsoAt K r p hpr
  exact isoOfQuasiIsoAt (upperTruncationMap K r) p

/-- A common termwise lower bound is retained. -/
theorem brutalUpper_isStrictlyGE (K : CochainComplex A ℤ) (a r : ℤ)
    [K.IsStrictlyGE a] : (brutalUpper K r).IsStrictlyGE a := by
  infer_instance

/-- Together with a common lower bound, the quotient has finite support. -/
theorem brutalUpper_finiteWindow {J : Type*} [Category J]
    (K : J ⥤ CochainComplex A ℤ) (a r : ℤ)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a) :
    ∀ j, ((brutalUpper (K.obj j) r).IsStrictlyGE a ∧
      (brutalUpper (K.obj j) r).IsStrictlyLE r) := by
  intro j
  letI := hK j
  exact ⟨brutalUpper_isStrictlyGE (K.obj j) a r, by infer_instance⟩

/-- The actual categorical kernel of the quotient projection. -/
abbrev upperTruncationKernel (K : CochainComplex A ℤ) (r : ℤ) : CochainComplex A ℤ :=
  Limits.kernel (upperTruncationMap K r)

/-- The projection is an epimorphism degree by degree. -/
theorem upperTruncationMap_epi (K : CochainComplex A ℤ) (r : ℤ) :
    Epi (upperTruncationMap K r) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases hi : i ≤ r
  · rw [upperTruncationMap_f K r i hi]
    infer_instance
  · exact epi_of_target_iso_zero _ (brutalUpper_isZero_X K r i (lt_of_not_ge hi)).isoZero

/-- The kernel really vanishes in every degree retained by the quotient. -/
theorem upperTruncationKernel_isZero_X (K : CochainComplex A ℤ) (r i : ℤ)
    (hi : i ≤ r) : IsZero ((upperTruncationKernel K r).X i) := by
  haveI : IsIso ((upperTruncationMap K r).f i) := by
    rw [upperTruncationMap_f K r i hi]
    infer_instance
  apply IsZero.of_mono_eq_zero ((kernel.ι (upperTruncationMap K r)).f i)
  apply (cancel_mono ((upperTruncationMap K r).f i)).mp
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, zero_comp] using
    HomologicalComplex.congr_hom (kernel.condition (upperTruncationMap K r)) i

/-- Ordinary kernel cohomology vanishes in all the required degrees. -/
theorem upperTruncationKernel_homology_isZero (K : CochainComplex A ℤ)
    (r i : ℤ) (hi : i ≤ r) : IsZero ((upperTruncationKernel K r).homology i) :=
  (HomologicalComplex.ExactAt.of_isZero (upperTruncationKernel_isZero_X K r i hi)).isZero_homology

/-- Thus the kernel has the strict lower bound `r + 1`. -/
theorem upperTruncationKernel_isStrictlyGE (K : CochainComplex A ℤ) (r : ℤ) :
    (upperTruncationKernel K r).IsStrictlyGE (r + 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact upperTruncationKernel_isZero_X K r i (by omega)

/-- The specified kernel and projection form a genuine short exact sequence. -/
theorem upperTruncation_shortExact (K : CochainComplex A ℤ) (r : ℤ) :
    (ShortComplex.kernelSequence (upperTruncationMap K r)).ShortExact := by
  letI := upperTruncationMap_epi K r
  exact { exact := ShortComplex.kernelSequence_exact _
          epi_g := upperTruncationMap_epi K r }

/-- The diagram map has source exactly `K`, avoiding any choice of an
identification with `K ⋙ 𝟭 _`. -/
def upperTruncationDiagramMap {J : Type*} [Category J]
    (K : J ⥤ CochainComplex A ℤ) (r : ℤ) : K ⟶ K ⋙ brutalUpperFunctor r where
  app j := upperTruncationMap (K.obj j) r
  naturality _ _ f := upperTruncationMap_naturality (K.map f) r

section Colimit

variable {J : Type*} [Category J] [HasColimitsOfShape J A]
  (K : J ⥤ CochainComplex A ℤ)
  [HasColimit K] (r : ℤ) [HasColimit (K ⋙ brutalUpperFunctor r)]

/-- A termwise common lower bound passes to the termwise colimit, without
requiring exactness of colimits. -/
theorem colimit_isStrictlyGE (a : ℤ) (hK : ∀ j, (K.obj j).IsStrictlyGE a) :
    (colimit K).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (isColimitOfPreserves (HomologicalComplex.eval A (up ℤ) i)
    (colimit.isColimit K)).isZero_pt
  apply Functor.isZero
  intro j
  letI := hK j
  exact (K.obj j).isZero_of_isStrictlyGE a i hi

/-- The colimit/truncation isomorphism is the canonical `colimit.post` map. -/
def brutalUpperColimitIso :
    colimit (K ⋙ brutalUpperFunctor r) ≅ brutalUpper (colimit K) r := by
  letI := brutalUpper_preservesColimitsOfShape (A := A) J r
  exact asIso (colimit.post K (brutalUpperFunctor r))

@[simp]
theorem brutalUpperColimitIso_hom :
    (brutalUpperColimitIso K r).hom = colimit.post K (brutalUpperFunctor r) := rfl

/-- The isomorphism respects the actual colimit injections. -/
@[reassoc]
theorem ι_brutalUpperColimitIso (j : J) :
    colimit.ι (K ⋙ brutalUpperFunctor r) j ≫ (brutalUpperColimitIso K r).hom =
      (brutalUpperFunctor r).map (colimit.ι K j) :=
  colimit.ι_post K (brutalUpperFunctor r) j

/-- Truncating a termwise colimit commutes with its quotient projection. -/
theorem filteredColimit_brutal_compatibility :
    colimMap (upperTruncationDiagramMap K r) ≫
        (brutalUpperColimitIso K r).hom = upperTruncationMap (colimit K) r := by
  apply colimit.hom_ext
  intro j
  simp only [ι_colimMap_assoc, ι_brutalUpperColimitIso,
    upperTruncationDiagramMap]
  exact (upperTruncationMap_naturality (colimit.ι K j) r).symm

end Colimit

section Derived

variable [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]

/-- The total-right-derived homology map of the specified brutal projection. -/
abbrev upperTruncationHomologyMap (K : CochainComplex A ℤ) (r p : ℤ) :=
  (homology F p).map (upperTruncationMap K r)

/-- The bound is imposed on the chosen total derived functor itself, rather
than on the underived functor or on a different model. -/
def PreservesDerivedLowerBounds : Prop :=
  ∀ (X : DerivedCategory A) (n : ℤ), X.IsGE n → ((functor F).obj X).IsGE n

/-- Kernel vanishing after actual total right derivation. -/
theorem upperTruncationKernel_derived_isZero
    (hF : PreservesDerivedLowerBounds F) (K : CochainComplex A ℤ)
    (r i : ℤ) (hi : i ≤ r) :
    IsZero ((homology F i).obj (upperTruncationKernel K r)) := by
  haveI := upperTruncationKernel_isStrictlyGE K r
  haveI := hF (DerivedCategory.Q.obj (upperTruncationKernel K r)) (r + 1)
    (by infer_instance)
  exact DerivedCategory.isZero_of_isGE _ (r + 1) i (by omega)

/-- The two vanishings needed by the long exact sequence at a fixed degree. -/
theorem upperTruncationKernel_derived_vanishes
    (hF : PreservesDerivedLowerBounds F) (K : CochainComplex A ℤ)
    (r p : ℤ) (hpr : p + 1 ≤ r) :
    IsZero ((homology F p).obj (upperTruncationKernel K r)) ∧
      IsZero ((homology F (p + 1)).obj (upperTruncationKernel K r)) :=
  ⟨upperTruncationKernel_derived_isZero F hF K r p (by omega),
    upperTruncationKernel_derived_isZero F hF K r (p + 1) hpr⟩

section Triangulated

variable [(functor F).CommShift ℤ] [(functor F).IsTriangulated]

/-- Long exact homology gives fixed-degree stability for the specified brutal
projection. No finite cohomological dimension or upper bound on `K` is needed. -/
theorem fixedDegreeStable
    (hF : PreservesDerivedLowerBounds F) (K : CochainComplex A ℤ)
    (r p : ℤ) (hpr : p + 1 ≤ r) :
    IsIso (upperTruncationHomologyMap F K r p) := by
  let T := (functor F).mapTriangle.obj
    (DerivedCategory.triangleOfSES (upperTruncation_shortExact K r))
  have hT : T ∈ distTriang (DerivedCategory B) :=
    (functor F).map_distinguished _
      (DerivedCategory.triangleOfSES_distinguished (upperTruncation_shortExact K r))
  have hz := upperTruncationKernel_derived_vanishes F hF K r p hpr
  haveI : Mono ((DerivedCategory.homologyFunctor B p).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT p).mpr
      (hz.1.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor B p).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT p (p + 1)).mpr
      (hz.2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor B p).map T.mor₂)

/-- The unique inverse of the canonical fixed-degree map, whose invertibility
was proved above. -/
def fixedDegreeIso
    (hF : PreservesDerivedLowerBounds F) (K : CochainComplex A ℤ)
    (r p : ℤ) (hpr : p + 1 ≤ r) :
    (homology F p).obj K ≅ (homology F p).obj (brutalUpper K r) := by
  letI := fixedDegreeStable F hF K r p hpr
  exact asIso (upperTruncationHomologyMap F K r p)

@[simp]
theorem fixedDegreeIso_hom
    (hF : PreservesDerivedLowerBounds F) (K : CochainComplex A ℤ)
    (r p : ℤ) (hpr : p + 1 ≤ r) :
    (fixedDegreeIso F hF K r p hpr).hom = upperTruncationHomologyMap F K r p := rfl

end Triangulated

variable {J : Type*} [Category J] [HasColimitsOfShape J A]
  (K : J ⥤ CochainComplex A ℤ)
  [HasColimit K] (r p : ℤ) [HasColimit (K ⋙ brutalUpperFunctor r)]
  [HasColimit (K ⋙ homology F p)]
  [HasColimit ((K ⋙ brutalUpperFunctor r) ⋙ homology F p)]

/-- The actual comparison square, including the truncation maps on both sides.
This identity needs no invertibility assumption. Once stability is established,
its vertical arrows are the fixed-degree isomorphisms. -/
theorem colimitComparison_commutes_with_truncation :
    colimMap (whiskerRight (upperTruncationDiagramMap K r) (homology F p)) ≫
        colimitComparison F (K ⋙ brutalUpperFunctor r) p ≫
        (homology F p).map (brutalUpperColimitIso K r).hom =
      colimitComparison F K p ≫ upperTruncationHomologyMap F (colimit K) r p := by
  apply colimit.hom_ext
  intro j
  simp only [ι_colimMap_assoc, whiskerRight_app,
    upperTruncationDiagramMap, ι_colimitComparison_assoc, colimitStageMap,
    upperTruncationHomologyMap]
  rw [← Functor.map_comp, ι_brutalUpperColimitIso,
    ← Functor.map_comp, ← Functor.map_comp, ← upperTruncationMap_naturality]

section StableComparison

variable [(functor F).CommShift ℤ] [(functor F).IsTriangulated]

/-- The left end of the comparison square is the colimit of the specified
fixed-degree isomorphisms. -/
def fixedDegreeColimitIso (hF : PreservesDerivedLowerBounds F) (hpr : p + 1 ≤ r) :
    colimit (K ⋙ homology F p) ≅
      colimit ((K ⋙ brutalUpperFunctor r) ⋙ homology F p) := by
  let τ := whiskerRight (upperTruncationDiagramMap K r) (homology F p)
  letI (j : J) : IsIso (τ.app j) := fixedDegreeStable F hF (K.obj j) r p hpr
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso (colimMap τ)

omit [HasColimitsOfShape J A] [HasColimit K] [HasColimit (K ⋙ brutalUpperFunctor r)] in
@[simp]
theorem fixedDegreeColimitIso_hom (hF : PreservesDerivedLowerBounds F)
    (hpr : p + 1 ≤ r) :
    (fixedDegreeColimitIso F K r p hF hpr).hom =
      colimMap (whiskerRight (upperTruncationDiagramMap K r) (homology F p)) := rfl

/-- Both vertical maps are the fixed-degree isomorphisms, and both horizontal
comparisons are the pre-existing `colimitComparison`. -/
theorem fixedDegreeIso_colimitComparison (hF : PreservesDerivedLowerBounds F)
    (hpr : p + 1 ≤ r) :
    (fixedDegreeColimitIso F K r p hF hpr).hom ≫
        colimitComparison F (K ⋙ brutalUpperFunctor r) p ≫
        (homology F p).map (brutalUpperColimitIso K r).hom =
      colimitComparison F K p ≫ (fixedDegreeIso F hF (colimit K) r p hpr).hom :=
  colimitComparison_commutes_with_truncation F K r p

end StableComparison

end Derived

end CategoryTheory.Functor.RightDerived.Cochain
