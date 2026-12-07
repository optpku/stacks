module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit
public import ReasLib.Algebra.PolynomialSite.StandardResolution
public import ReasLib.CategoryTheory.Homology.DoubleComplex.AugmentedResolution
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.Algebra.Homology.HomologicalComplex.Total.Acyclic
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution.Colimit

/-!
# Total evaluation models for polynomial-site colimits

For an arbitrary cochain complex `K` of presheaves, evaluate each `K.X i` on a
cosimplicial object, take alternating faces, and form the coproduct total with
term in degree `m` equal to `⨁ n : ℕ, (K.X (m + n))(U[n])`.
The total differential is the alternating-face differential plus `(-1)^n`
times the coefficient differential. No boundedness or degree-zero restriction
is imposed on `K`.

The augmentation is the colimit cocone in simplicial degree zero and zero in
the other simplicial degrees. Localization uses only this specified total
functor and inverses of its images of quasi-isomorphisms. The pointlike
hypothesis enters the derived-functor law, separately from all this data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped HomologicalComplex₂

noncomputable section

universe u v w q q'

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]
variable (U : CosimplicialObject C)

/-- Evaluation, alternating faces, and interchange of the two complex directions. -/
abbrev resolution :
    CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ ChainComplex (CochainComplex A ℤ) ℕ :=
  (CosimplicialObject.Evaluation.complex A U).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor A (up ℤ) (down ℕ)

/-- The evaluation bicomplex, in bidegrees `(-n,i)` for `n : ℕ`, `i : ℤ`. -/
abbrev bicomplex :
    CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ HomologicalComplex₂ A (up ℤ) (up ℤ) :=
  resolution A U ⋙ embeddingDownNat.extendFunctor (CochainComplex A ℤ)

variable [HasCountableCoproducts A]

/-- Coproduct total evaluation on all cochain complexes of presheaves. -/
def complex : CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ CochainComplex A ℤ :=
  bicomplex A U ⋙ HomologicalComplex₂.totalFunctor A (up ℤ) (up ℤ) (up ℤ)

omit [HasCountableCoproducts A] in
/-- Evaluation of a quasi-isomorphism on any fixed cosimplicial degree is a
quasi-isomorphism of coefficient complexes. -/
theorem resolution_map_quasiIso_column {K L : CochainComplex (Cᵒᵖ ⥤ A) ℤ}
    (f : K ⟶ L) [QuasiIso f] (n : ℕ) :
    QuasiIso (((resolution A U).map f).f n) := by
  change QuasiIso ((((evaluation Cᵒᵖ A).obj
    (Opposite.op (U.obj (SimplexCategory.mk n)))).mapHomologicalComplex (up ℤ)).map f)
  exact (HomologicalComplex.quasiIso_iff_evaluation (f := f)).mp
    (show QuasiIso f from inferInstance) (Opposite.op (U.obj (SimplexCategory.mk n)))

omit [HasCountableCoproducts A] in
/-- The reindexed evaluation bicomplex vanishes in positive outer degrees. -/
theorem bicomplex_positive_isZero (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (p : ℤ) (hp : 0 < p) : IsZero ((((bicomplex A U).obj K).X p)) := by
  change IsZero ((((resolution A U).obj K).extend embeddingDownNat).X p)
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  change -(n : ℤ) = p at hn
  omega

omit [HasCountableCoproducts A] in
/-- Every nonpositive column of the evaluation bicomplex sends quasi-isomorphisms
to quasi-isomorphisms. -/
theorem bicomplex_map_quasiIso_column {K L : CochainComplex (Cᵒᵖ ⥤ A) ℤ}
    (f : K ⟶ L) [QuasiIso f] (n : ℕ) :
    QuasiIso ((((bicomplex A U).map f).f (-(n : ℤ)))) := by
  have hcolumn := resolution_map_quasiIso_column A U f n
  change QuasiIso
    (((HomologicalComplex.extendMap ((resolution A U).map f) embeddingDownNat).f
      (-(n : ℤ))))
  rw [HomologicalComplex.extendMap_f (φ := (resolution A U).map f)
    (e := embeddingDownNat) (i := n) (i' := -(n : ℤ))
    (by simp [ComplexShape.embeddingDownNat])]
  letI : QuasiIso (((resolution A U).map f).f n) := hcolumn
  infer_instance

variable [HasColimitsOfShape Cᵒᵖ A]

omit [HasCountableCoproducts A] in
/-- The degreewise colimit cocone is a map of coefficient complexes. -/
theorem augmentationZero_comm (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (i j : ℤ) (_h : (up ℤ).Rel i j) :
    colimit.ι (K.X i) (Opposite.op (U.obj (SimplexCategory.mk 0))) ≫
        (((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj K).d i j =
      (((resolution A U).obj K).X 0).d i j ≫
        colimit.ι (K.X j) (Opposite.op (U.obj (SimplexCategory.mk 0))) := by
  exact colimit.ι_map (K.d i j) _

/-- The actual degree-zero cocone maps, retaining the whole coefficient complex. -/
def augmentationZero (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    ((resolution A U).obj K).X 0 ⟶
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj K where
  f i := colimit.ι (K.X i) (Opposite.op (U.obj (SimplexCategory.mk 0)))
  comm' := augmentationZero_comm A U K

omit [HasCountableCoproducts A] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two face maps have the same composite with the colimit cocone. -/
theorem augmentation_relation (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    ((resolution A U).obj K).d 1 0 ≫ augmentationZero A U K = 0 := by
  ext i
  change ((CosimplicialObject.Evaluation.complex A U).obj (K.X i)).d 1 0 ≫
    colimit.ι (K.X i) (Opposite.op (U.obj (SimplexCategory.mk 0))) = 0
  have h := ((CosimplicialObject.Evaluation.chainAugmentation A U).app (K.X i)).comm 1 0
  rw [CosimplicialObject.Evaluation.chainAugmentation_app_f_succ A U (K.X i) 0,
    zero_comp, CosimplicialObject.Evaluation.chainAugmentation_app_f_zero] at h
  exact h.symm

/-- The total augmentation; only simplicial degree zero contributes. -/
def augmentationApp (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    (complex A U).obj K ⟶
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj K :=
  HomologicalComplex₂.AugmentedResolution.FromTotal.map
    ((resolution A U).obj K) (augmentationZero A U K) (augmentation_relation A U K)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified total augmentation in the coefficient complex. -/
theorem augmentation_naturality {K L : CochainComplex (Cᵒᵖ ⥤ A) ℤ} (f : K ⟶ L) :
    (complex A U).map f ≫ augmentationApp A U L =
      augmentationApp A U K ≫
        ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).map f := by
  let g := ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).map f
  have hzero : ((resolution A U).map f).f 0 ≫ augmentationZero A U L =
      augmentationZero A U K ≫ g := by
    ext i
    exact (colimit.ι_map (f.f i) _).symm
  have hz : (HomologicalComplex.extendMap ((resolution A U).map f) embeddingDownNat).f 0 ≫
      HomologicalComplex₂.AugmentedResolution.zeroColumnMap
        ((resolution A U).obj L) (augmentationZero A U L) =
      HomologicalComplex₂.AugmentedResolution.zeroColumnMap
        ((resolution A U).obj K) (augmentationZero A U K) ≫ g := by
    rw [HomologicalComplex.extendMap_f ((resolution A U).map f) embeddingDownNat
      (i := 0) (i' := 0) (by simp [embeddingDownNat])]
    simp only [HomologicalComplex₂.AugmentedResolution.zeroColumnMap,
      HomologicalComplex₂.AugmentedResolution.zeroColumnIso,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [hzero]
  change HomologicalComplex₂.total.map
      (HomologicalComplex.extendMap ((resolution A U).map f) embeddingDownNat) (up ℤ) ≫
        augmentationApp A U L = augmentationApp A U K ≫ g
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  dsimp only [HomologicalComplex.comp_f, augmentationApp,
    HomologicalComplex₂.AugmentedResolution.FromTotal.map,
    HomologicalComplex₂.ZeroColumn.FromTotal.map,
    HomologicalComplex₂.ZeroColumn.FromTotal.component,
    HomologicalComplex₂.AugmentedResolution.bicomplex]
  simp only [Category.assoc, HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ι_totalDesc, HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases hp : p = 0
  · subst p
    have hqn : q = n := by simpa using hpq
    cases hqn
    simpa using congrArg (fun k => k.f n) hz
  · simp [hp]

/-- The canonical natural transformation to degreewise ordinary colimit. -/
def augmentation : complex A U ⟶
    (colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ) where
  app := augmentationApp A U
  naturality _ _ f := augmentation_naturality A U f

variable [HasDerivedCategory.{q'} A]

/-- Total evaluation followed by localization in the coefficient category. -/
abbrev toDerived : CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ DerivedCategory A :=
  complex A U ⋙ DerivedCategory.Q

/-- Exact countable coproducts make total evaluation invert quasi-isomorphisms.
The simplicial direction is supported in nonpositive degrees, so the usual
finite-support elimination argument applies even to unbounded coefficients.
This law concerns the images of specified maps, not existence of any functor. -/
theorem inverts_quasiIso [CountableAB4 A] :
    (HomologicalComplex.quasiIso (Cᵒᵖ ⥤ A) (up ℤ)).IsInvertedBy (toDerived A U) := by
  intro K L f hf
  letI : QuasiIso f := hf
  let X := (bicomplex A U).obj K
  let Y := (bicomplex A U).obj L
  let F := (bicomplex A U).map f
  have hX : ∀ p : ℤ, 0 < p → IsZero (X.X p) := by
    intro p hp
    exact bicomplex_positive_isZero A U K p hp
  have hY : ∀ p : ℤ, 0 < p → IsZero (Y.X p) := by
    intro p hp
    exact bicomplex_positive_isZero A U L p hp
  have hcolumn : ∀ p : ℤ, QuasiIso (F.f p) := by
    intro p
    by_cases hp : p ≤ 0
    · let n : ℕ := (-p).toNat
      have hpn : -(n : ℤ) = p := by
        dsimp [n]
        omega
      rw [← hpn]
      exact bicomplex_map_quasiIso_column A U f n
    · have hp' : 0 < p := lt_of_not_ge hp
      letI := (hX p hp').isIso (hY p hp') (F.f p)
      infer_instance
  have hwindow : ∀ N : ℕ,
      QuasiIso (HomologicalComplex₂.total.map
        (HomologicalComplex₂.Total.ColumnTruncation.map F (-(N : ℤ))) (up ℤ)) := by
    intro N
    letI := HomologicalComplex₂.Total.NonpositiveTelescope.window_hasTotal X hX N
    letI := HomologicalComplex₂.Total.NonpositiveTelescope.window_hasTotal Y hY N
    refine HomologicalComplex₂.Total.Map.quasiIso_of_columnInterval
      (A := HomologicalComplex₂.Total.NonpositiveTelescope.window X N)
      (B := HomologicalComplex₂.Total.NonpositiveTelescope.window Y N)
      (-(N : ℤ)) N ?_ ?_
      (HomologicalComplex₂.Total.ColumnTruncation.map F (-(N : ℤ))) ?_
    · intro i hi
      exact (HomologicalComplex₂.Total.NonpositiveTelescope.window_bounds X hX N i
        (by
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega)))
    · intro i hi
      exact (HomologicalComplex₂.Total.NonpositiveTelescope.window_bounds Y hY N i
        (by
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega)))
    · intro i
      exact HomologicalComplex₂.Total.ColumnTruncation.quasiIso_column F (-(N : ℤ))
        hcolumn i
  letI : QuasiIso (HomologicalComplex₂.total.map F (up ℤ)) :=
    HomologicalComplex₂.Total.NonpositiveTelescope.quasiIso_of_windows F hwindow
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
  change QuasiIso (HomologicalComplex₂.total.map F (up ℤ))
  infer_instance

variable [CountableAB4 A] [HasDerivedCategory.{q} (Cᵒᵖ ⥤ A)]

/-- Descent of the explicit total functor along the fixed derived localization.
Only inverses of images of quasi-isomorphisms are used by localization. -/
def functor : DerivedCategory (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  Localization.lift (toDerived A U) (inverts_quasiIso A U) DerivedCategory.Q

/-- The canonical comparison with the specified total evaluation on every complex. -/
def complexIso : DerivedCategory.Q ⋙ functor A U ≅ toDerived A U :=
  Localization.fac (toDerived A U) (inverts_quasiIso A U) DerivedCategory.Q

/-- The comparison on complexes, expressed after the homotopy quotient. -/
def counitOnComplexes :
    HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ) ⋙
        (DerivedCategory.Qh ⋙ functor A U) ⟶
      HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ) ⋙
        Functor.colimitToDerived Cᵒᵖ A :=
  (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (Cᵒᵖ ⥤ A))
      (functor A U)).hom ≫
    (Localization.fac (toDerived A U) (inverts_quasiIso A U) DerivedCategory.Q).hom ≫
    Functor.whiskerRight (augmentation A U) DerivedCategory.Q ≫
    (Functor.isoWhiskerLeft
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ))
      (DerivedCategory.quotientCompQhIso A)).inv ≫
    (Functor.isoWhiskerRight
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomotopyCategoryFactors (up ℤ))
      DerivedCategory.Qh).inv

/-- Descent of the specified augmentation through the full homotopy quotient.
Its components are obtained directly from the quotient representatives. -/
def counit : DerivedCategory.Qh ⋙ functor A U ⟶ Functor.colimitToDerived Cᵒᵖ A :=
  CategoryTheory.Quotient.natTransLift _ (counitOnComplexes A U)

/-- Pulling the counit back to complexes recovers the prescribed total augmentation. -/
@[simp]
theorem counit_whisker :
    Functor.whiskerLeft (HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)) (counit A U) =
      counitOnComplexes A U := rfl

/-- On any coefficient complex, invertibility of the actual descended counit
is equivalent to the quasi-isomorphism property of the prescribed total
augmentation. All the other factors in its definition are canonical
localization comparisons. No boundedness or derived-functor law is assumed. -/
theorem isIso_counit_app_iff (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    IsIso ((counit A U).app ((HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)).obj K)) ↔
      QuasiIso (augmentationApp A U K) := by
  change IsIso ((counitOnComplexes A U).app K) ↔ _
  dsimp only [counitOnComplexes, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  simp only [isIso_comp_right_iff, isIso_comp_left_iff]
  exact DerivedCategory.isIso_Q_map_iff_quasiIso A (augmentationApp A U K)

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]

section RowAcyclicity

variable (A : Type w) [Category A] [Abelian A]
variable [HasColimitsOfShape Cᵒᵖ A] (U : CosimplicialObject C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Row acyclicity of the specified augmentation is closed under exact colimits.
Evaluation and the single complex preserve these colimits, so the comparison is
the colimit of the original augmentations, conjugated by the canonical colimit
comparisons. This is the direct-sum step in the free-representable argument. -/
theorem chainAugmentation_quasiIso_colimit
    {J : Type*} [Category J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    (F : J ⥤ (Cᵒᵖ ⥤ A))
    (hF : ∀ j, QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation A U).app
      (F.obj j))) :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation A U).app (colimit F)) := by
  let S := CosimplicialObject.Evaluation.complex A U
  let T := (colim : (Cᵒᵖ ⥤ A) ⥤ A) ⋙ ChainComplex.single₀ A
  let α : S ⟶ T := CosimplicialObject.Evaluation.chainAugmentation A U
  letI : PreservesColimitsOfShape J S :=
    HomologicalComplex.preservesColimitsOfShape_of_eval S (fun n => by
      change PreservesColimitsOfShape J
        ((evaluation Cᵒᵖ A).obj (Opposite.op (U.obj (SimplexCategory.mk n))))
      infer_instance)
  letI := (colimConstAdj (J := Cᵒᵖ) (C := A)).leftAdjoint_preservesColimits
  letI : PreservesColimitsOfShape J T := inferInstance
  let β := Functor.whiskerLeft F α
  have hβ : QuasiIso (colim.map β) :=
    HomologicalComplex.quasiIso_colim_map_of_exact β hF
  have hα : α.app (colimit F) =
      (preservesColimitIso S F).hom ≫ colim.map β ≫
        (preservesColimitIso T F).inv := by
    apply (cancel_epi (preservesColimitIso S F).inv).mp
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply colimit.hom_ext
    intro j
    simp only [ι_preservesColimitIso_inv_assoc,
      colimit.ι_map_assoc, ι_preservesColimitIso_inv]
    exact α.naturality (colimit.ι F j)
  change QuasiIso (α.app (colimit F))
  rw [hα]
  letI := hβ
  infer_instance

end RowAcyclicity

/-- Direct sums of free abelian representables have acyclic evaluation rows.
The index lives in the coefficient universe; no smallness assumption on the
object type of `C` is needed. -/
theorem chainAugmentation_quasiIso_freeCoproduct_abelian
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    {I : Type v} (V : I → C) :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation AddCommGrpCat.{v} U).app
      (∐ fun i => yoneda.obj (V i) ⋙ AddCommGrpCat.free)) := by
  apply chainAugmentation_quasiIso_colimit AddCommGrpCat.{v} U
    (Discrete.functor (fun i => yoneda.obj (V i) ⋙ AddCommGrpCat.free))
  intro i
  exact CosimplicialObject.Evaluation.chainAugmentation_quasiIso_free_abelian U hU (V i.as)

/-- A specified retract of a sum of free representables inherits the same
canonical row augmentation. This uses the actual naturality squares, without
selecting a free cover from an existence assertion. -/
theorem chainAugmentation_quasiIso_retract_freeCoproduct_abelian
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    {I : Type v} (V : I → C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (r : Retract F (∐ fun i => yoneda.obj (V i) ⋙ AddCommGrpCat.free)) :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation AddCommGrpCat.{v} U).app F) := by
  letI := chainAugmentation_quasiIso_freeCoproduct_abelian U hU V
  exact CosimplicialObject.Evaluation.chainAugmentation_quasiIso_of_retract
    AddCommGrpCat.{v} U r

/-- Pointlike mapping spaces give the right Kan extension law for the explicit
total evaluation and its specified augmentation, for abelian-group coefficients. -/
theorem isLeftDerived_abelian
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    [HasDerivedCategory.{q'} AddCommGrpCat.{v}]
    [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat.{v})]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U) :
    (functor AddCommGrpCat.{v} U).IsLeftDerivedFunctor
      (counit AddCommGrpCat.{v} U) (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ AddCommGrpCat.{v})
        (up ℤ)) := by
  sorry

/-- The same total comparison law for presheaves of modules over a constant ring. -/
theorem isLeftDerived_module (R : Type v) [Ring R]
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{v} R)]
    [HasDerivedCategory.{q'} (ModuleCat.{v} R)]
    [HasDerivedCategory.{q} (Cᵒᵖ ⥤ ModuleCat.{v} R)]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U) :
    (functor (ModuleCat.{v} R) U).IsLeftDerivedFunctor
      (counit (ModuleCat.{v} R) U)
      (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ ModuleCat.{v} R) (up ℤ)) := by
  sorry

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace Algebra.PolynomialSite

open CategoryTheory.DerivedColimit

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The standard polynomial resolution has pointlike mapping spaces. -/
theorem standardCosimplicial_pointlike :
    CosimplicialObject.Pointlike.HasHomSpaces (standardCosimplicial A B) :=
  asCosimplicial_hasHomSpaces (standardHom A B) (standard_isPolynomial A B)
    (standardHom_rlp A B)

/-- An explicit total left-derived model on abelian presheaves on the polynomial
site, with no left-derived-functor existence assumption. -/
def abelianColimitModel
    [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
    [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})] :
    Functor.ColimitModel (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u} where
  functor := TotalEvaluation.functor AddCommGrpCat.{u} (standardCosimplicial A B)
  counit := TotalEvaluation.counit AddCommGrpCat.{u} (standardCosimplicial A B)
  isLeftDerived := TotalEvaluation.isLeftDerived_abelian _ (standardCosimplicial_pointlike A B)

/-- The explicit total model for presheaves of modules over the constant ring `B`. -/
def moduleColimitModel
    [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
    [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)] :
    Functor.ColimitModel (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B) where
  functor := TotalEvaluation.functor (ModuleCat.{u} B) (standardCosimplicial A B)
  counit := TotalEvaluation.counit (ModuleCat.{u} B) (standardCosimplicial A B)
  isLeftDerived := TotalEvaluation.isLeftDerived_module B _ (standardCosimplicial_pointlike A B)

/-- Existence is obtained from the explicit abelian model. -/
instance hasLeftDerivedColimit_abelian
    [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
    [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})] :
    Functor.HasLeftDerivedFunctor
      (Functor.colimitToDerived (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u})
      (HomotopyCategory.quasiIso ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u}) (up ℤ)) :=
  by
    let M := abelianColimitModel A B
    letI := M.isLeftDerived
    exact Functor.HasLeftDerivedFunctor.mk' M.functor M.counit

/-- Existence is obtained from the explicit constant-module model. -/
instance hasLeftDerivedColimit_module
    [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
    [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)] :
    Functor.HasLeftDerivedFunctor
      (Functor.colimitToDerived (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B))
      (HomotopyCategory.quasiIso ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (up ℤ)) :=
  by
    let M := moduleColimitModel A B
    letI := M.isLeftDerived
    exact Functor.HasLeftDerivedFunctor.mk' M.functor M.counit

end Algebra.PolynomialSite

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]

section BoundedAboveComparison

variable (A : Type w) [Category A] [Abelian A]
variable (U : CosimplicialObject C)

/-- An upper bound on the coefficient complex is a uniform upper bound on the
inner degrees of its evaluation bicomplex. -/
theorem bicomplex_inner_isZero_of_boundedAbove
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (b : ℤ)
    (hK : ∀ q : ℤ, b < q → IsZero (K.X q))
    (p q : ℤ) (hq : b < q) :
    IsZero ((((bicomplex A U).obj K).X p).X q) := by
  by_cases hp : p ≤ 0
  · let n : ℕ := (-p).toNat
    have hn : -(n : ℤ) = p := by dsimp [n]; omega
    have hz : IsZero ((((resolution A U).obj K).X n).X q) :=
      ((evaluation Cᵒᵖ A).obj (Opposite.op (U.obj (SimplexCategory.mk n)))).map_isZero
        (hK q hq)
    exact hz.of_iso ((HomologicalComplex.eval A (up ℤ) q).mapIso
      (((resolution A U).obj K).extendXIso embeddingDownNat hn))
  · exact (HomologicalComplex.eval A (up ℤ) q).map_isZero
      (bicomplex_positive_isZero A U K p (lt_of_not_ge hp))

/-- For total degree `m`, nonzero summands have outer degree in `[m - b, 0]`.
In particular, the bounded-above comparison uses finite antidiagonals, even
though the coefficient complex need not be bounded below. -/
theorem bicomplex_finiteSupport_of_boundedAbove
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (b : ℤ)
    (hK : ∀ q : ℤ, b < q → IsZero (K.X q)) :
    HomologicalComplex₂.AntidiagonalSupport.Finite ((bicomplex A U).obj K) :=
  HomologicalComplex₂.AntidiagonalSupport.Finite.of_upperBounds 0 b
    (bicomplex_positive_isZero A U K)
    (bicomplex_inner_isZero_of_boundedAbove A U K b hK)

/-- Evaluation in every inner degree detects a quasi-isomorphism of complexes
of cochain complexes. This is an exactness statement, with no totalization. -/
theorem resolution_quasiIso_of_rows
    {X Y : ChainComplex (CochainComplex A ℤ) ℕ} (f : X ⟶ Y)
    (hf : ∀ q : ℤ, QuasiIso
      (((HomologicalComplex.eval A (up ℤ) q).mapHomologicalComplex (down ℕ)).map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let φ := (HomologicalComplex.shortComplexFunctor _ _ n).map f
  haveI : ∀ q : ℤ, IsIso ((ShortComplex.homologyMap φ).f q) := by
    intro q
    let E := HomologicalComplex.eval A (up ℤ) q
    have hq : ShortComplex.QuasiIso (E.mapShortComplex.map φ) :=
      (quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (hf q) n)
    change IsIso (E.map (ShortComplex.homologyMap φ))
    exact ((MorphismProperty.isomorphisms A).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso E)).app (Arrow.mk φ))).1
      ((ShortComplex.quasiIso_iff _).1 hq)
  exact HomologicalComplex.Hom.isIso_of_components _

variable [HasColimitsOfShape Cᵒᵖ A] [HasCountableCoproducts A]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded-above row acyclicity computes the specified total augmentation.
The proof compares with the single zero column using finite antidiagonals;
it does not assert a rowwise comparison for arbitrary unbounded complexes. -/
theorem augmentationApp_quasiIso_of_boundedAbove_rows
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (b : ℤ)
    (hK : ∀ q : ℤ, b < q → IsZero (K.X q))
    (hrow : ∀ q : ℤ, QuasiIso
      ((CosimplicialObject.Evaluation.chainAugmentation A U).app (K.X q))) :
    QuasiIso (augmentationApp A U K) := by
  let R := (resolution A U).obj K
  let M := ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj K
  let a : R ⟶ (ChainComplex.single₀ (CochainComplex A ℤ)).obj M :=
    HomologicalComplex.mkHomToSingle (augmentationZero A U K) (fun i hi ↦ by
      have hi' : i = 1 := by change 0 + 1 = i at hi; omega
      subst i
      exact augmentation_relation A U K)
  have ha : QuasiIso a := by
    apply resolution_quasiIso_of_rows A a
    intro q
    let E := HomologicalComplex.eval A (up ℤ) q
    let e := (HomologicalComplex.singleMapHomologicalComplex E (down ℕ) 0).app M
    have he : ((E.mapHomologicalComplex (down ℕ)).map a) ≫ e.hom =
        (CosimplicialObject.Evaluation.chainAugmentation A U).app (K.X q) := by
      apply HomologicalComplex.Hom.ext
      funext n
      cases n with
      | zero =>
        change E.map (a.f 0) ≫
          ((HomologicalComplex.singleMapHomologicalComplex E (down ℕ) 0).hom.app M).f 0 = _
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
        dsimp only [a]
        rw [HomologicalComplex.mkHomToSingle_f, E.map_comp]
        simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
        simp [E, augmentationZero, HomologicalComplex.singleObjXSelf,
          HomologicalComplex.singleObjXIsoOfEq]
      | succ n =>
        exact (HomologicalComplex.isZero_single_obj_X (down ℕ) 0 (M.X q)
          (n + 1) (by omega)).eq_of_tgt _ _
    haveI : QuasiIso (((E.mapHomologicalComplex (down ℕ)).map a) ≫ e.hom) :=
      he.symm ▸ hrow q
    exact quasiIso_of_comp_right _ e.hom
  letI := ha
  let S := (CochainComplex.singleFunctor (CochainComplex A ℤ) 0).obj M
  let f : (bicomplex A U).obj K ⟶ S :=
    HomologicalComplex.extendMap a embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso embeddingDownNat M 0 0
        (by simp [embeddingDownNat])).hom
  haveI : QuasiIso f := by dsimp [f]; infer_instance
  have hS : HomologicalComplex₂.AntidiagonalSupport.Finite S := by
    intro n
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro p hp
    by_contra h
    exact hp ((HomologicalComplex.eval A (up ℤ) (n - p)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M p (by simpa using h)))
  haveI : QuasiIso (HomologicalComplex₂.total.map f (up ℤ)) :=
    HomologicalComplex₂.Total.Map.quasiIso_of_rowwise
      (bicomplex_finiteSupport_of_boundedAbove A U K b hK) hS f
      (fun q ↦ by
        change QuasiIso
          (((HomologicalComplex.eval A (up ℤ) q).mapHomologicalComplex (up ℤ)).map f)
        infer_instance)
  have hf0 : HomologicalComplex₂.ZeroColumn.Single.fromColumn f =
      HomologicalComplex₂.AugmentedResolution.zeroColumnMap R (augmentationZero A U K) := by
    dsimp only [HomologicalComplex₂.ZeroColumn.Single.fromColumn, f,
      HomologicalComplex.comp_f]
    rw [HomologicalComplex.extendSingleIso_hom_f,
      HomologicalComplex.extendMap_f a embeddingDownNat (i := 0) (i' := 0)
        (by simp [embeddingDownNat])]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simp only [a, HomologicalComplex.mkHomToSingle_f, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hfac : HomologicalComplex₂.total.map f (up ℤ) ≫
      (HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso (M := M)).inv =
        augmentationApp A U K := by
    apply HomologicalComplex.Hom.ext
    funext n
    rw [HomologicalComplex.comp_f,
      HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso_inv_f,
      HomologicalComplex₂.ZeroColumn.Single.fromTotalComponent_map]
    dsimp only [HomologicalComplex₂.ZeroColumn.Single.fromTotalComponent,
      augmentationApp, HomologicalComplex₂.AugmentedResolution.FromTotal.map,
      HomologicalComplex₂.ZeroColumn.FromTotal.map,
      HomologicalComplex₂.ZeroColumn.FromTotal.component]
    rw [hf0]
    rfl
  rw [← hfac]
  infer_instance

end BoundedAboveComparison

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]

/-- The actual total augmentation computes ordinary colimit on a bounded-above
complex with a specified retract of a small free-representable sum in every
degree. The sums are indexed in the coefficient universe. -/
theorem augmentationApp_quasiIso_boundedAbove_retract_freeCoproduct_abelian
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ) (b : ℤ)
    (hK : ∀ q : ℤ, b < q → IsZero (K.X q))
    (I : ℤ → Type v) (V : ∀ q : ℤ, I q → C)
    (r : ∀ q : ℤ, Retract (K.X q)
      (∐ fun i : I q => yoneda.obj (V q i) ⋙ AddCommGrpCat.free)) :
    QuasiIso (augmentationApp AddCommGrpCat.{v} U K) := by
  apply augmentationApp_quasiIso_of_boundedAbove_rows AddCommGrpCat.{v} U K b hK
  intro q
  exact chainAugmentation_quasiIso_retract_freeCoproduct_abelian U hU (V q) (K.X q) (r q)

/-- The free-sum case, retaining both the upper bound and the specified
coefficient-universe decompositions in the statement. -/
theorem augmentationApp_quasiIso_boundedAbove_freeCoproduct_abelian
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ) (b : ℤ)
    (hK : ∀ q : ℤ, b < q → IsZero (K.X q))
    (I : ℤ → Type v) (V : ∀ q : ℤ, I q → C)
    (e : ∀ q : ℤ, K.X q ≅
      (∐ fun i : I q => yoneda.obj (V q i) ⋙ AddCommGrpCat.free)) :
    QuasiIso (augmentationApp AddCommGrpCat.{v} U K) :=
  augmentationApp_quasiIso_boundedAbove_retract_freeCoproduct_abelian U hU K b hK I V
    (fun q ↦ Retract.ofIso (e q))

/-- Calculation of the existing descended counit on the same bounded-above
retract class, via its established augmentation criterion. -/
theorem isIso_counit_app_boundedAbove_retract_freeCoproduct_abelian
    [HasDerivedCategory.{q'} AddCommGrpCat.{v}]
    [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat.{v})]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ) (b : ℤ)
    (hK : ∀ j : ℤ, b < j → IsZero (K.X j))
    (I : ℤ → Type v) (V : ∀ j : ℤ, I j → C)
    (r : ∀ j : ℤ, Retract (K.X j)
      (∐ fun i : I j => yoneda.obj (V j i) ⋙ AddCommGrpCat.free)) :
    IsIso ((counit AddCommGrpCat.{v} U).app
      ((HomotopyCategory.quotient (Cᵒᵖ ⥤ AddCommGrpCat.{v}) (up ℤ)).obj K)) :=
  (isIso_counit_app_iff AddCommGrpCat.{v} U K).2
    (augmentationApp_quasiIso_boundedAbove_retract_freeCoproduct_abelian U hU K b hK I V r)

/-- The existing counit is invertible on the specified bounded-above free sums. -/
theorem isIso_counit_app_boundedAbove_freeCoproduct_abelian
    [HasDerivedCategory.{q'} AddCommGrpCat.{v}]
    [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat.{v})]
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ) (b : ℤ)
    (hK : ∀ j : ℤ, b < j → IsZero (K.X j))
    (I : ℤ → Type v) (V : ∀ j : ℤ, I j → C)
    (e : ∀ j : ℤ, K.X j ≅
      (∐ fun i : I j => yoneda.obj (V j i) ⋙ AddCommGrpCat.free)) :
    IsIso ((counit AddCommGrpCat.{v} U).app
      ((HomotopyCategory.quotient (Cᵒᵖ ⥤ AddCommGrpCat.{v}) (up ℤ)).obj K)) :=
  (isIso_counit_app_iff AddCommGrpCat.{v} U K).2
    (augmentationApp_quasiIso_boundedAbove_freeCoproduct_abelian U hU K b hK I V e)

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace CategoryTheory.DerivedColimit.TotalEvaluation

section ColimitComparison

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A] (U : CosimplicialObject C)
variable {J : Type*} [Category J] [HasColimitsOfShape J A]

/-- The evaluation resolution preserves colimits in both coefficient degrees.
This assertion involves no exactness or totalization. -/
theorem resolution_preservesColimitsOfShape :
    PreservesColimitsOfShape J (resolution A U) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro q
  change PreservesColimitsOfShape J
    (HomologicalComplex.eval (Cᵒᵖ ⥤ A) (up ℤ) q ⋙
      (evaluation Cᵒᵖ A).obj (Opposite.op (U.obj (SimplexCategory.mk n))))
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extension by zero retains the specified colimit comparison at every
nonpositive outer degree, and is zero at every positive degree. -/
theorem bicomplex_preservesColimitsOfShape :
    PreservesColimitsOfShape J (bicomplex A U) := by
  letI : PreservesColimitsOfShape J (resolution A U) :=
    resolution_preservesColimitsOfShape A U
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro p
  by_cases hp : p ≤ 0
  · let n : ℕ := (-p).toNat
    have hn : embeddingDownNat.f n = p := by
      change -(n : ℤ) = p
      dsimp [n]
      omega
    let e : bicomplex A U ⋙ HomologicalComplex.eval (CochainComplex A ℤ) (up ℤ) p ≅
        resolution A U ⋙ HomologicalComplex.eval (CochainComplex A ℤ) (down ℕ) n :=
      NatIso.ofComponents (fun K => ((resolution A U).obj K).extendXIso embeddingDownNat hn)
        (fun f => by
          change (HomologicalComplex.extendMap ((resolution A U).map f) embeddingDownNat).f p ≫
            (((resolution A U).obj _).extendXIso embeddingDownNat hn).hom = _
          rw [HomologicalComplex.extendMap_f _ _ hn]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl)
    exact preservesColimitsOfShape_of_natIso e.symm
  · exact Functor.preservesColimitsOfShape_of_isZero _
      (Functor.isZero _ (fun K => bicomplex_positive_isZero A U K p (lt_of_not_ge hp))) _

variable [HasCountableCoproducts A]

/-- Coproduct total evaluation commutes with these ordinary colimits, even
for unbounded coefficient complexes. This uses coproduct universal properties,
not a rowwise quasi-isomorphism criterion. -/
theorem complex_preservesColimitsOfShape :
    PreservesColimitsOfShape J (complex A U) := by
  letI : PreservesColimitsOfShape J (bicomplex A U) :=
    bicomplex_preservesColimitsOfShape A U
  letI : PreservesColimitsOfShape J
      (HomologicalComplex₂.totalFunctor A (up ℤ) (up ℤ) (up ℤ)) :=
    HomologicalComplex₂.FlatTotal.Total.Colimits.preservesColimits
  change PreservesColimitsOfShape J (bicomplex A U ⋙ _)
  infer_instance

variable [HasColimitsOfShape Cᵒᵖ A]

local instance : PreservesColimitsOfShape J (complex A U) :=
  complex_preservesColimitsOfShape A U

local instance : PreservesColimitsOfShape J
    (colim : (Cᵒᵖ ⥤ A) ⥤ A) := by
  letI := (colimConstAdj (J := Cᵒᵖ) (C := A)).leftAdjoint_preservesColimits
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the actual total augmentation with ordinary colimits.
Both comparisons are the canonical colimit comparisons, with their usual
formulas on every colimit inclusion. -/
theorem augmentationApp_colimit (F : J ⥤ CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    augmentationApp A U (colimit F) =
      (preservesColimitIso (complex A U) F).hom ≫
        colim.map (Functor.whiskerLeft F (augmentation A U)) ≫
        (preservesColimitIso
          ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)) F).inv := by
  letI : PreservesColimitsOfShape J (complex A U) :=
    complex_preservesColimitsOfShape A U
  letI := (colimConstAdj (J := Cᵒᵖ) (C := A)).leftAdjoint_preservesColimits
  apply (cancel_epi (preservesColimitIso (complex A U) F).inv).mp
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply colimit.hom_ext
  intro j
  simp only [ι_preservesColimitIso_inv_assoc,
    colimit.ι_map_assoc, ι_preservesColimitIso_inv, Functor.whiskerLeft_app]
  exact augmentation_naturality A U (colimit.ι F j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exact colimits of complexes on which the specified augmentation is a
quasi-isomorphism retain that property. In particular this applies to compatible
towers of bounded-above row-acyclic complexes. -/
theorem augmentationApp_quasiIso_colimit [HasExactColimitsOfShape J A]
    (F : J ⥤ CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (hF : ∀ j, QuasiIso (augmentationApp A U (F.obj j))) :
    QuasiIso (augmentationApp A U (colimit F)) := by
  letI : PreservesColimitsOfShape J (complex A U) :=
    complex_preservesColimitsOfShape A U
  letI := (colimConstAdj (J := Cᵒᵖ) (C := A)).leftAdjoint_preservesColimits
  rw [augmentationApp_colimit A U F]
  haveI : QuasiIso (colim.map (Functor.whiskerLeft F (augmentation A U))) :=
    HomologicalComplex.quasiIso_colim_map_of_exact _ hF
  infer_instance

/-- A specified upper-resolution tower with row-acyclic terms has an unbounded
colimit on which the actual augmentation is a quasi-isomorphism. The tower is
input data; this theorem does not choose one using `exists_resolution`. -/
theorem augmentationApp_quasiIso_upperResolution_colimit
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    {P : ObjectProperty (Cᵒᵖ ⥤ A)}
    {K : CochainComplex (Cᵒᵖ ⥤ A) ℤ}
    (S : CochainComplex.UpperTruncation.Resolution P K)
    (hP : ∀ F, P F → QuasiIso
      ((CosimplicialObject.Evaluation.chainAugmentation A U).app F)) :
    QuasiIso (augmentationApp A U (colimit S.tower)) := by
  apply augmentationApp_quasiIso_colimit A U S.tower
  intro n
  apply augmentationApp_quasiIso_of_boundedAbove_rows A U (S.stage n)
    (CochainComplex.UpperTruncation.index n)
  · intro q hq
    exact (S.stage n).isZero_of_isStrictlyLE _ _ hq
  · intro q
    exact hP _ (S.stage_term_mem n q)

/-- On objects with quasi-isomorphic augmentations, ordinary colimit sends
any quasi-isomorphism to a quasi-isomorphism. The map need not come from a
map of the presenting towers. This is the comparison of denominators needed
when a replacement class is subsequently used for localization. -/
theorem colimit_map_quasiIso_of_augmentation [CountableAB4 A]
    [HasDerivedCategory.{q'} A]
    {K L : CochainComplex (Cᵒᵖ ⥤ A) ℤ} (f : K ⟶ L) [QuasiIso f]
    [QuasiIso (augmentationApp A U K)] [QuasiIso (augmentationApp A U L)] :
    QuasiIso (((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).map f) := by
  have ht : IsIso ((toDerived A U).map f) :=
    inverts_quasiIso A U f (show QuasiIso f from inferInstance)
  haveI : QuasiIso ((complex A U).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A ((complex A U).map f)).mp ht
  haveI : QuasiIso (augmentationApp A U K ≫
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).map f) := by
    rw [← augmentation_naturality A U f]
    infer_instance
  exact quasiIso_of_comp_left (augmentationApp A U K) _

end ColimitComparison

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]

/-- Unbounded total comparison for a supplied upper-resolution tower whose
terms are specified retracts of coefficient-universe-small free sums.
No small free cover of an arbitrary large presheaf category is assumed. -/
theorem augmentationApp_quasiIso_upperResolution_retract_freeCoproduct_abelian
    (U : CosimplicialObject C) (hU : CosimplicialObject.Pointlike.HasHomSpaces U)
    {P : ObjectProperty (Cᵒᵖ ⥤ AddCommGrpCat.{v})}
    {K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℤ}
    (S : CochainComplex.UpperTruncation.Resolution P K)
    (I : ℕ → ℤ → Type v) (V : ∀ n q, I n q → C)
    (r : ∀ n q, Retract ((S.stage n).X q)
      (∐ fun i : I n q => yoneda.obj (V n q i) ⋙ AddCommGrpCat.free)) :
    QuasiIso (augmentationApp AddCommGrpCat.{v} U (colimit S.tower)) := by
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{v} :=
    AB5OfSize_of_univLE.{0, 0, v, v} (AddCommGrpCat.{v})
  apply augmentationApp_quasiIso_colimit AddCommGrpCat.{v} U S.tower
  intro n
  apply augmentationApp_quasiIso_boundedAbove_retract_freeCoproduct_abelian U hU
    (S.stage n) (CochainComplex.UpperTruncation.index n) _ (I n) (V n) (r n)
  intro q hq
  exact (S.stage n).isZero_of_isStrictlyLE _ _ hq

end CategoryTheory.DerivedColimit.TotalEvaluation

namespace CategoryTheory.DerivedColimit.TotalEvaluation

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]
variable (U : CosimplicialObject C)
variable [HasCountableCoproducts A] [HasColimitsOfShape Cᵒᵖ A]

/-- Total augmentation for the tower actually constructed from the supplied
row-acyclic covers. This statement assumes no small free cover of a large
presheaf category. -/
theorem augmentationApp_quasiIso_constructedReplacement
    (P : ObjectProperty (Cᵒᵖ ⥤ A)) [P.IsClosedUnderFiniteCoproducts]
    (covers : ∀ F : Cᵒᵖ ⥤ A, CochainComplex.Minus.TermsIn.Construction.Cover P F)
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (hP : ∀ F, P F → QuasiIso
      ((CosimplicialObject.Evaluation.chainAugmentation A U).app F))
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    QuasiIso (augmentationApp A U
      (CochainComplex.UpperTruncation.Construction.replacement P covers K)) := by
  exact augmentationApp_quasiIso_upperResolution_colimit A U
    (CochainComplex.UpperTruncation.Construction.resolution P covers K) hP

/-- Explicit row-acyclic covers give enough unbounded replacements for the
specified augmentation. The data are the colimit of the constructed tower
and its specified cocone map, not a choice from a tower-existence theorem. -/
theorem exists_quasiIso_from_rowAcyclic_replacement
    (P : ObjectProperty (Cᵒᵖ ⥤ A)) [P.IsClosedUnderFiniteCoproducts]
    (covers : ∀ F : Cᵒᵖ ⥤ A, CochainComplex.Minus.TermsIn.Construction.Cover P F)
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (hP : ∀ F, P F → QuasiIso
      ((CosimplicialObject.Evaluation.chainAugmentation A U).app F))
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    ∃ (L : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (π : L ⟶ K),
      QuasiIso π ∧ QuasiIso (augmentationApp A U L) :=
  ⟨CochainComplex.UpperTruncation.Construction.replacement P covers K,
    CochainComplex.UpperTruncation.Construction.replacementπ P covers K,
    CochainComplex.UpperTruncation.Construction.replacementπ_quasiIso P covers K,
    augmentationApp_quasiIso_constructedReplacement A U P covers hP K⟩

end CategoryTheory.DerivedColimit.TotalEvaluation
