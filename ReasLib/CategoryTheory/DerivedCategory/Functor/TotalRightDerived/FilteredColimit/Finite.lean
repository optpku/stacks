module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

@[expose] public section

/-!
# Finite-window total-derived colimit comparison

The comparison is the existing canonical map induced by the colimit injections. The proof
uses finite brutal filtration, degreewise split short exact sequences, derived connecting
maps, exact colimits, and the five lemma. Single factors are computed by injective
resolutions, including negative homology and arbitrary integer shifts.

Shift compatibility and triangulatedness refer to the actual selected total derived functor.
They are explicit hypotheses: a bare global Kan-extension witness is not silently treated as
a pointwise or triangulated computation witness. The argument works for any colimit shape
whose colimits are exact, including filtered colimits with that property.

-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe w uA vA wA uB vB wB

namespace CategoryTheory.Functor.RightDerived.Cochain

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]

variable {J : Type*} [Category J]


section Connecting

variable [(functor F).CommShift ℤ]

/-- The connecting map obtained by applying the specified total derived functor to the
canonical triangle of a short exact sequence. -/
def shortExactConnectingMap {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (p : ℤ) :
    (homology F p).obj S.X₃ ⟶ (homology F (p + 1)).obj S.X₁ :=
  DerivedCategory.HomologySequence.δ
    ((functor F).mapTriangle.obj (DerivedCategory.triangleOfSES hS)) p (p + 1)

/-- Naturality includes the connecting map, not just the two cochain maps in a short
exact sequence. No comparison map is assumed invertible. -/
@[reassoc]
theorem shortExactConnectingMap_naturality
    {S T : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) (p : ℤ) :
    (homology F p).map f.τ₃ ≫ shortExactConnectingMap F hT p =
      shortExactConnectingMap F hS p ≫ (homology F (p + 1)).map f.τ₁ := by
  exact (DerivedCategory.homologyFunctor B 0).homologySequenceδ_naturality
    _ _ ((functor F).mapTriangle.map (DerivedCategory.triangleOfSES.map hS hT f))
    p (p + 1) rfl

variable [HasColimitsOfShape J (CochainComplex A ℤ)]

/-- The stagewise connecting maps of a short exact sequence of diagrams. -/
def shortExactConnectingNatTrans (S : ShortComplex (J ⥤ CochainComplex A ℤ))
    (hS : S.ShortExact) (p : ℤ) :
    S.X₃ ⋙ homology F p ⟶ S.X₁ ⋙ homology F (p + 1) where
  app j := shortExactConnectingMap F
    (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j)) p
  naturality i j f := by
    change (homology F p).map (S.X₃.map f) ≫ _ =
      _ ≫ (homology F (p + 1)).map (S.X₁.map f)
    exact shortExactConnectingMap_naturality F
      (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj i))
      (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j))
      { τ₁ := S.X₁.map f
        τ₂ := S.X₂.map f
        τ₃ := S.X₃.map f
        comm₁₂ := S.f.naturality f
        comm₂₃ := S.g.naturality f } p

/-- The connecting square for the actual colimit comparisons. The target sequence is the
image under `colim`; its exactness is explicit here, so the lemma also applies to individual
sequences whose colimits are exact without a global AB5 assumption. -/
@[reassoc]
theorem colimitComparison_connecting (S : ShortComplex (J ⥤ CochainComplex A ℤ))
    (hS : S.ShortExact) (hcolim : (S.map colim).ShortExact) (p : ℤ)
    [HasColimit (S.X₃ ⋙ homology F p)]
    [HasColimit (S.X₁ ⋙ homology F (p + 1))] :
    colimMap (shortExactConnectingNatTrans F S hS p) ≫
        colimitComparison F S.X₁ (p + 1) =
      colimitComparison F S.X₃ p ≫ shortExactConnectingMap F hcolim p := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, ι_colimitComparison, ι_colimitComparison_assoc]
  exact (shortExactConnectingMap_naturality F
    (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j)) hcolim
    { τ₁ := colimit.ι S.X₁ j
      τ₂ := colimit.ι S.X₂ j
      τ₃ := colimit.ι S.X₃ j
      comm₁₂ := ι_colimMap S.f j
      comm₂₃ := ι_colimMap S.g j } p).symm

omit [HasColimitsOfShape J (CochainComplex A ℤ)] in
/-- Shifting the support of a single complex changes total-derived homology from `p`
to `p - a`. This uses the specified shift structure on the actual derived functor. -/
def singleShiftHomologyIso (a p : ℤ) :
    CochainComplex.singleFunctor A a ⋙ homology F p ≅
      CochainComplex.singleFunctor A 0 ⋙ homology F (p - a) :=
  (Functor.isoWhiskerLeft
    (CochainComplex.singleFunctor A a ⋙ (DerivedCategory.Q ⋙ functor F))
    ((DerivedCategory.homologyFunctor B 0).shiftIso a (p - a) p (by omega))).symm ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight
    (((CochainComplex.singleFunctors A).postcomp
      (DerivedCategory.Q ⋙ functor F)).shiftIso a 0 a (add_zero a))
    (DerivedCategory.homologyFunctor B (p - a))

omit [HasColimitsOfShape J (CochainComplex A ℤ)] in
/-- The support-shift identification respects the canonical images of the colimit
injections; this fixes the comparison map used by the shifted single base case. -/
@[reassoc]
theorem singleShiftHomologyIso_colimit_ι (D : J ⥤ A) [HasColimit D]
    (a p : ℤ) (j : J) :
    (homology F p).map ((CochainComplex.singleFunctor A a).map (colimit.ι D j)) ≫
        (singleShiftHomologyIso F a p).hom.app (colimit D) =
      (singleShiftHomologyIso F a p).hom.app (D.obj j) ≫
        (homology F (p - a)).map
          ((CochainComplex.singleFunctor A 0).map (colimit.ι D j)) :=
  (singleShiftHomologyIso F a p).hom.naturality (colimit.ι D j)

/-- The five consecutive terms around the middle object of a derived long exact sequence.
The middle homology degree is `p + 1`. -/
def shortExactHomologySequence {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (p : ℤ) : ComposableArrows B 4 :=
  ComposableArrows.mk₄ (shortExactConnectingMap F hS p)
    ((homology F (p + 1)).map S.f) ((homology F (p + 1)).map S.g)
    (shortExactConnectingMap F hS (p + 1))

/-- Exactness of the canonical derived sequence. -/
theorem shortExactHomologySequence_exact [(functor F).IsTriangulated]
    {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) (p : ℤ) :
    (shortExactHomologySequence F hS p).Exact := by
  let T := (functor F).mapTriangle.obj (DerivedCategory.triangleOfSES hS)
  have hT := (functor F).map_distinguished _
    (DerivedCategory.triangleOfSES_distinguished hS)
  apply ComposableArrows.exact_of_δ₀
  · exact (DerivedCategory.HomologySequence.exact₁ T hT p (p + 1)).exact_toComposableArrows
  apply ComposableArrows.exact_of_δ₀
  · exact (DerivedCategory.HomologySequence.exact₂ T hT (p + 1)).exact_toComposableArrows
  exact (DerivedCategory.HomologySequence.exact₃ T hT (p + 1)
    (p + 1 + 1)).exact_toComposableArrows

/-- Exactness of a short complex of diagrams can be checked at each index. -/
theorem shortComplex_exact_of_evaluation (S : ShortComplex (J ⥤ B))
    (h : ∀ j, (S.map ((evaluation J B).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply Functor.isZero
  intro j
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h j)).of_iso
    (S.mapHomologyIso ((evaluation J B).obj j)).symm

/-- Exact colimits preserve two consecutive arrows known to be exact at every stage. -/
theorem colimit_exact_of_evaluation [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
    {D E G : J ⥤ B} (f : D ⟶ E) (g : E ⟶ G)
    (h : ∀ j, (ComposableArrows.mk₂ (f.app j) (g.app j)).Exact) :
    (ComposableArrows.mk₂ (colimMap f) (colimMap g)).Exact := by
  let S : ShortComplex (J ⥤ B) := ShortComplex.mk f g (by
    ext j
    exact (h j).toIsComplex.zero 0)
  have hS : S.Exact := shortComplex_exact_of_evaluation S (fun j => (h j).exact 0)
  exact (hS.map colim).exact_toComposableArrows

/-- Colimit of the five consecutive stagewise homology arrows. -/
def colimitShortExactHomologySequence [HasColimitsOfShape J B]
    (S : ShortComplex (J ⥤ CochainComplex A ℤ)) (hS : S.ShortExact) (p : ℤ) :
    ComposableArrows B 4 :=
  ComposableArrows.mk₄ (colimMap (shortExactConnectingNatTrans F S hS p))
    (colimMap (whiskerRight S.f (homology F (p + 1))))
    (colimMap (whiskerRight S.g (homology F (p + 1))))
    (colimMap (shortExactConnectingNatTrans F S hS (p + 1)))

/-- The top row in the comparison diagram is exact by exactness of colimits in `B`. -/
theorem colimitShortExactHomologySequence_exact [(functor F).IsTriangulated]
    [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
    (S : ShortComplex (J ⥤ CochainComplex A ℤ)) (hS : S.ShortExact) (p : ℤ) :
    (colimitShortExactHomologySequence F S hS p).Exact := by
  apply ComposableArrows.exact_of_δ₀
  · apply colimit_exact_of_evaluation
    intro j
    exact (shortExactHomologySequence_exact F
      (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j)) p).exact 0 |>.exact_toComposableArrows
  apply ComposableArrows.exact_of_δ₀
  · apply colimit_exact_of_evaluation
    intro j
    exact (shortExactHomologySequence_exact F
      (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j)) p).exact 1 |>.exact_toComposableArrows
  apply colimit_exact_of_evaluation
  intro j
  exact (shortExactHomologySequence_exact F
    (hS.map_of_exact ((evaluation J (CochainComplex A ℤ)).obj j)) p).exact 2 |>.exact_toComposableArrows

/-- All five vertical maps are the specified colimit comparisons. In particular the two
outside squares use connecting-map compatibility, not just cochain naturality. -/
def shortExactColimitComparison [HasColimitsOfShape J B]
    (S : ShortComplex (J ⥤ CochainComplex A ℤ)) (hS : S.ShortExact)
    (hcolim : (S.map colim).ShortExact) (p : ℤ) :
    colimitShortExactHomologySequence F S hS p ⟶ shortExactHomologySequence F hcolim p :=
  ComposableArrows.homMk₄
    (colimitComparison F S.X₃ p) (colimitComparison F S.X₁ (p + 1))
    (colimitComparison F S.X₂ (p + 1)) (colimitComparison F S.X₃ (p + 1))
    (colimitComparison F S.X₁ (p + 1 + 1))
    (colimitComparison_connecting F S hS hcolim p)
    (colimitComparison_naturality F S.f (p + 1))
    (colimitComparison_naturality F S.g (p + 1))
    (colimitComparison_connecting F S hS hcolim (p + 1))

/-- Five-lemma step for the actual comparison: if the four surrounding comparisons are
invertible, the middle comparison is invertible. Exactness of the colimit sequence in `A`
is stated separately; exactness in `B` is the only colimit condition used in the proof. -/
theorem colimitComparison_isIso_of_shortExact [(functor F).IsTriangulated]
    [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
    (S : ShortComplex (J ⥤ CochainComplex A ℤ)) (hS : S.ShortExact)
    (hcolim : (S.map colim).ShortExact) (p : ℤ)
    [IsIso (colimitComparison F S.X₃ p)]
    [IsIso (colimitComparison F S.X₁ (p + 1))]
    [IsIso (colimitComparison F S.X₃ (p + 1))]
    [IsIso (colimitComparison F S.X₁ (p + 1 + 1))] :
    IsIso (colimitComparison F S.X₂ (p + 1)) := by
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (colimitShortExactHomologySequence_exact F S hS p)
    (shortExactHomologySequence_exact F hcolim p)
    (shortExactColimitComparison F S hS hcolim p)
    (by change Epi (colimitComparison F S.X₃ p); infer_instance)
    (by change IsIso (colimitComparison F S.X₁ (p + 1)); infer_instance)
    (by change IsIso (colimitComparison F S.X₃ (p + 1)); infer_instance)
    (by change Mono (colimitComparison F S.X₁ (p + 1 + 1)); infer_instance)

end Connecting

end CategoryTheory.Functor.RightDerived.Cochain

namespace CategoryTheory.Functor.RightDerived.Cochain.FilteredColimit.Finite

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]

variable {J : Type*} [Category J]

/-- A diagram of cochain complexes has a common lower bound when every stage is zero below
`a`.  This is the exact uniformity condition used in the Stacks finite-window argument. -/
def CommonLowerBound (K : J ⥤ CochainComplex A ℤ) (a : ℤ) : Prop :=
  ∀ j, (K.obj j).IsStrictlyGE a

/-- A finite window records both the common lower and upper support bounds. -/
def InFiniteWindow (K : J ⥤ CochainComplex A ℤ) (a b : ℤ) : Prop :=
  (a ≤ b) ∧ (CommonLowerBound K a) ∧ ∀ j, (K.obj j).IsStrictlyLE b

omit [HasDerivedCategory A] in
theorem commonLowerBound_iff (K : J ⥤ CochainComplex A ℤ) (a : ℤ) :
    CommonLowerBound K a ↔ ∀ j n, n < a → IsZero ((K.obj j).X n) := by
  constructor
  · intro h j n hn
    letI := h j
    exact (K.obj j).isZero_of_isStrictlyGE a n hn
  · intro h j
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact h j n hn

/-- The single-complex comparison is available in every nonnegative degree.  The negative
degrees needed by the finite-window induction are supplied by the separate bounded-below
vanishing argument, rather than by coercing an integer degree to `ℕ`. -/
theorem singleDegree_comparison_isIso
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    (D : J ⥤ A) [HasColimit D]
    [HasColimit (D ⋙ CochainComplex.singleFunctor A 0)]
    (q : ℕ)
    [HasColimit ((D ⋙ CochainComplex.singleFunctor A 0) ⋙ homology F (Int.ofNat q))]
    [HasColimit (D ⋙ F.rightDerived q)]
    [PreservesColimit D (CochainComplex.singleFunctor A 0)]
    (hRD : IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q)) := by
  exact (colimitComparison_single_isIso_iff F D q).mpr hRD

/-- Negative homology of a single object vanishes by the same injective resolution
that computes its ordinary right derived functors. No lower-bound preservation hypothesis
on the chosen total derived model is required. -/
theorem single_negative_homology_isZero
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    {X : A} (n : ℤ) (hn : n < 0) :
    IsZero ((homology F n).obj ((CochainComplex.singleFunctor A 0).obj X)) := by
  let I := injectiveResolution X
  let M : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex
  haveI : M.IsStrictlyGE 0 := by infer_instance
  exact (DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj M) 0 n hn).of_iso
    (((DerivedCategory.homologyFunctor B n).mapIso
      (injectiveResolutionValueIso F I)).symm)

/-- A single supported in degree `a` has no total-derived homology below `a`. -/
theorem single_support_homology_isZero
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    [(functor F).CommShift ℤ] {X : A} (a p : ℤ) (hp : p < a) :
    IsZero ((homology F p).obj ((CochainComplex.singleFunctor A a).obj X)) :=
  (single_negative_homology_isZero F (p - a) (by omega)).of_iso
    ((singleShiftHomologyIso F a p).app X)

/-- All integer degrees and all single support degrees are covered. Negative ordinary
indices use the resolution vanishing theorem; nonnegative indices use the canonical ordinary
right-derived comparisons. -/
theorem single_support_comparison_isIso
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    [(functor F).CommShift ℤ]
    [HasColimitsOfShape J (CochainComplex A ℤ)] [HasColimitsOfShape J B]
    (D : J ⥤ A) [HasColimit D] (a p : ℤ)
    [PreservesColimit D (CochainComplex.singleFunctor A a)]
    (hRD : ∀ q : ℕ, IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F (D ⋙ CochainComplex.singleFunctor A a) p) := by
  haveI : PreservesColimit D (CochainComplex.singleFunctor A 0 ⋙ homology F (p - a)) := by
    by_cases hp : p - a < 0
    · have hz : IsZero (CochainComplex.singleFunctor A 0 ⋙ homology F (p - a)) :=
        Functor.isZero _ (fun X => single_negative_homology_isZero F (X := X) (p - a) hp)
      letI := Functor.preservesColimitsOfShape_of_isZero _ hz J
      infer_instance
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hp)
      rw [hq]
      letI := hRD q
      letI := preservesColimit_of_isIso_post (F.rightDerived q) D
      exact preservesColimit_of_natIso D (singleHomologyIso F q).symm
  haveI : PreservesColimit D (CochainComplex.singleFunctor A a ⋙ homology F p) :=
    preservesColimit_of_natIso D (singleShiftHomologyIso F a p).symm
  rw [colimitComparison_eq_post]
  haveI : IsIso (colimit.post (D ⋙ CochainComplex.singleFunctor A a) (homology F p) ≫
      (homology F p).map (colimit.post D (CochainComplex.singleFunctor A a))) := by
    rw [colimit.post_post]
    infer_instance
  exact IsIso.of_isIso_comp_right
    (colimit.post (D ⋙ CochainComplex.singleFunctor A a) (homology F p))
    ((homology F p).map (colimit.post D (CochainComplex.singleFunctor A a)))


/-- A diagram supported in exactly one degree is canonically the single of its evaluation
in that degree. Both maps are explicit identities in the supported degree and zero elsewhere. -/
def supportedSingleIso (K : J ⥤ CochainComplex A ℤ) (a : ℤ)
    (hlo : ∀ j, (K.obj j).IsStrictlyGE a) (hhi : ∀ j, (K.obj j).IsStrictlyLE a) :
    K ≅ (K ⋙ HomologicalComplex.eval A (up ℤ) a) ⋙ CochainComplex.singleFunctor A a :=
  NatIso.ofComponents (fun j => by
    letI := hlo j
    letI := hhi j
    exact
      { hom := HomologicalComplex.mkHomToSingle (𝟙 _) (fun i hi =>
          ((K.obj j).isZero_of_isStrictlyGE a i (by
            simp only [ComplexShape.up_Rel] at hi
            omega)).eq_of_src _ _)
        inv := HomologicalComplex.mkHomFromSingle (𝟙 _) (fun i hi =>
          ((K.obj j).isZero_of_isStrictlyLE a i (by
            simp only [ComplexShape.up_Rel] at hi
            omega)).eq_of_tgt _ _)
        hom_inv_id := by
          ext i
          obtain hi | rfl | hi := lt_trichotomy i a
          · exact ((K.obj j).isZero_of_isStrictlyGE a i hi).eq_of_src _ _
          · simp
          · exact ((K.obj j).isZero_of_isStrictlyLE a i hi).eq_of_src _ _
        inv_hom_id := by
          ext i
          by_cases hi : i = a
          · subst i; simp
          · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) a
              ((K.obj j).X a) i hi).eq_of_src _ _ })
    (fun {j k} f => by
      ext i
      by_cases hi : i = a
      · subst i
        simp [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
          HomologicalComplex.single_map_f_self]
      · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) a
          ((K.obj k).X a) i hi).eq_of_tgt _ _)

/-- The single base case applies to diagrams canonically supported in a single degree. -/
theorem supportedSingle_comparison_isIso
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    [(functor F).CommShift ℤ]
    [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (hlo : ∀ j, (K.obj j).IsStrictlyGE a) (hhi : ∀ j, (K.obj j).IsStrictlyLE a)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F K p) := by
  let D := K ⋙ HomologicalComplex.eval A (up ℤ) a
  letI : PreservesColimitsOfShape J (CochainComplex.singleFunctor A a) :=
    inferInstanceAs (PreservesColimitsOfShape J (HomologicalComplex.single A (up ℤ) a))
  haveI := single_support_comparison_isIso F D a p (fun q => hRD q D)
  haveI : IsIso (colimit.post (D ⋙ CochainComplex.singleFunctor A a) (homology F p)) := by
    rw [← colimitComparison_eq_post]
    infer_instance
  letI := preservesColimit_of_isIso_post (homology F p) (D ⋙ CochainComplex.singleFunctor A a)
  letI := preservesColimit_of_iso_diagram (homology F p) (supportedSingleIso K a hlo hhi).symm
  rw [colimitComparison_eq_post]
  infer_instance


-- The private filtration below uses mathlib's restriction/extension construction directly.
-- It exports no second public truncation API.

/-- The brutal quotient truncation retaining degrees at most `r`. -/
private abbrev brutalUpper (K : CochainComplex A ℤ) (r : ℤ) : CochainComplex A ℤ :=
  K.stupidTrunc (embeddingUpIntLE r)

/-- Functorial brutal upper truncation, using mathlib's restriction/extension model. -/
private abbrev brutalUpperFunctor (r : ℤ) : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  (embeddingUpIntLE r).stupidTruncFunctor A

/-- The specified identification in a retained degree. The index is computed,
not selected from an existence proof. -/
private def brutalUpperXIso (K : CochainComplex A ℤ) (r i : ℤ) (hi : i ≤ r) :
    (brutalUpper K r).X i ≅ K.X i :=
  K.stupidTruncXIso (embeddingUpIntLE r)
    (show (embeddingUpIntLE r).f (r - i).toNat = i by
      simp only [embeddingUpIntLE_f]; omega)

/-- Terms strictly above the cutoff are zero. -/
private theorem brutalUpper_isZero_X (K : CochainComplex A ℤ) (r i : ℤ) (hi : r < i) :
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
private theorem brutalUpper_d (K : CochainComplex A ℤ) (r i j : ℤ)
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
private def upperTruncationMap (K : CochainComplex A ℤ) (r : ℤ) : K ⟶ brutalUpper K r where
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
private theorem upperTruncationMap_f (K : CochainComplex A ℤ) (r i : ℤ) (hi : i ≤ r) :
    (upperTruncationMap K r).f i = (brutalUpperXIso K r i hi).inv := by
  dsimp [upperTruncationMap]
  rw [dif_pos hi]

@[simp]
private theorem upperTruncationMap_f_of_gt (K : CochainComplex A ℤ) (r i : ℤ) (hi : r < i) :
    (upperTruncationMap K r).f i = 0 := by
  dsimp [upperTruncationMap]
  rw [dif_neg (by omega)]

/-- Naturality of the actual quotient projection. -/
@[reassoc]
private theorem upperTruncationMap_naturality {K L : CochainComplex A ℤ}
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


/-- A common termwise lower bound is retained. -/
private theorem brutalUpper_isStrictlyGE (K : CochainComplex A ℤ) (a r : ℤ)
    [K.IsStrictlyGE a] : (brutalUpper K r).IsStrictlyGE a := by
  infer_instance


/-- The actual categorical kernel of the quotient projection. -/
private abbrev upperTruncationKernel (K : CochainComplex A ℤ) (r : ℤ) : CochainComplex A ℤ :=
  Limits.kernel (upperTruncationMap K r)

/-- The projection is an epimorphism degree by degree. -/
private theorem upperTruncationMap_epi (K : CochainComplex A ℤ) (r : ℤ) :
    Epi (upperTruncationMap K r) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases hi : i ≤ r
  · rw [upperTruncationMap_f K r i hi]
    infer_instance
  · exact epi_of_target_iso_zero _ (brutalUpper_isZero_X K r i (lt_of_not_ge hi)).isoZero

/-- The kernel really vanishes in every degree retained by the quotient. -/
private theorem upperTruncationKernel_isZero_X (K : CochainComplex A ℤ) (r i : ℤ)
    (hi : i ≤ r) : IsZero ((upperTruncationKernel K r).X i) := by
  haveI : IsIso ((upperTruncationMap K r).f i) := by
    rw [upperTruncationMap_f K r i hi]
    infer_instance
  apply IsZero.of_mono_eq_zero ((kernel.ι (upperTruncationMap K r)).f i)
  apply (cancel_mono ((upperTruncationMap K r).f i)).mp
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, zero_comp] using
    HomologicalComplex.congr_hom (kernel.condition (upperTruncationMap K r)) i


/-- Thus the kernel has the strict lower bound `r + 1`. -/
private theorem upperTruncationKernel_isStrictlyGE (K : CochainComplex A ℤ) (r : ℤ) :
    (upperTruncationKernel K r).IsStrictlyGE (r + 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact upperTruncationKernel_isZero_X K r i (by omega)

/-- The specified kernel and projection form a genuine short exact sequence. -/
private theorem upperTruncation_shortExact (K : CochainComplex A ℤ) (r : ℤ) :
    (ShortComplex.kernelSequence (upperTruncationMap K r)).ShortExact := by
  letI := upperTruncationMap_epi K r
  exact { exact := ShortComplex.kernelSequence_exact _
          epi_g := upperTruncationMap_epi K r }

/-- The diagram map has source exactly `K`, avoiding any choice of an
identification with `K ⋙ 𝟭 _`. -/
private def upperTruncationDiagramMap {J : Type*} [Category J]
    (K : J ⥤ CochainComplex A ℤ) (r : ℤ) : K ⟶ K ⋙ brutalUpperFunctor r where
  app j := upperTruncationMap (K.obj j) r
  naturality _ _ f := upperTruncationMap_naturality (K.map f) r

/-- A degreewise section of the brutal quotient. It is the retained-degree identification
below the cutoff and zero above it; it is not asserted to be a cochain map. -/
private def brutalQuotientDegreeSection (K : CochainComplex A ℤ) (r i : ℤ) :
    (brutalUpper K r).X i ⟶ K.X i :=
  if hi : i ≤ r then (brutalUpperXIso K r i hi).hom else 0

@[reassoc (attr := simp)]
private theorem brutalQuotientDegreeSection_comp (K : CochainComplex A ℤ) (r i : ℤ) :
    brutalQuotientDegreeSection K r i ≫ (upperTruncationMap K r).f i = 𝟙 _ := by
  by_cases hi : i ≤ r
  · simp [brutalQuotientDegreeSection, hi, upperTruncationMap_f K r i hi]
  · exact (brutalUpper_isZero_X K r i (by omega)).eq_of_src _ _

/-- The actual short exact sequence used by the filtration splits in each degree.
The splitting comes from the explicit degreewise section, without choosing a section. -/
private def brutalFiltrationDegreeSplitting (K : CochainComplex A ℤ) (r i : ℤ) :
    ((ShortComplex.kernelSequence (upperTruncationMap K r)).map
      (HomologicalComplex.eval A (up ℤ) i)).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _
    ((upperTruncation_shortExact K r).map_of_exact
      (HomologicalComplex.eval A (up ℤ) i)).exact
    (brutalQuotientDegreeSection K r i) (brutalQuotientDegreeSection_comp K r i)
    ((upperTruncation_shortExact K r).map_of_exact
      (HomologicalComplex.eval A (up ℤ) i)).mono_f


/-- Finite brutal-filtration comparison. Shift compatibility and triangulatedness are
required of the actual chosen total derived functor; ordinary right-derived comparison is
only used for the single factors. The proof removes the highest supported degree, compares
the associated short exact sequences including their connecting maps, and applies the five
lemma. -/
theorem finiteWindow_colimitComparison_isIso_of_triangulated
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    [(functor F).CommShift ℤ] [(functor F).IsTriangulated]
    (K : J ⥤ CochainComplex A ℤ) (a b p : ℤ) (hK : InFiniteWindow K a b)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A), IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F K p) := by
  have aux : ∀ n : ℕ, ∀ (K : J ⥤ CochainComplex A ℤ) (a b : ℤ),
      InFiniteWindow K a b → (b - a).toNat = n →
      ∀ p : ℤ, IsIso (colimitComparison F K p) := by
    intro n
    induction n with
    | zero =>
        intro K a b hK hn p
        have hab : a ≤ b := hK.1
        have hba : b = a := by omega
        subst b
        exact supportedSingle_comparison_isIso F K a p hK.2.1 hK.2.2 hRD
    | succ n ih =>
        intro K a b hK hn p
        have hab : a ≤ b := hK.1
        let r := b - 1
        let τ := upperTruncationDiagramMap K r
        haveI (j : J) : Epi (τ.app j) := upperTruncationMap_epi (K.obj j) r
        haveI : Epi τ := NatTrans.epi_of_epi_app τ
        let S := ShortComplex.kernelSequence τ
        have hS : S.ShortExact :=
          { exact := ShortComplex.kernelSequence_exact τ
            mono_f := by change Mono (kernel.ι τ); infer_instance
            epi_g := by change Epi τ; infer_instance }
        have hcolim : (S.map colim).ShortExact := hS.map_of_exact colim
        have hQ : InFiniteWindow S.X₃ a r := by
          refine ⟨by dsimp [r]; omega, ?_, ?_⟩
          · intro j
            letI := hK.2.1 j
            exact brutalUpper_isStrictlyGE (K.obj j) a r
          · intro j
            change (brutalUpper (K.obj j) r).IsStrictlyLE r
            infer_instance
        have hLo : ∀ j, (S.X₁.obj j).IsStrictlyGE b := by
          intro j
          let e := PreservesKernel.iso ((evaluation J (CochainComplex A ℤ)).obj j) τ
          haveI : CochainComplex.IsStrictlyGE
              (Limits.kernel (((evaluation J (CochainComplex A ℤ)).obj j).map τ)) (r + 1) := by
            change (upperTruncationKernel (K.obj j) r).IsStrictlyGE (r + 1)
            exact upperTruncationKernel_isStrictlyGE (K.obj j) r
          have h := CochainComplex.isStrictlyGE_of_iso e.symm (r + 1)
          change ((Limits.kernel τ).obj j).IsStrictlyGE b
          simpa [r] using h
        have hHi : ∀ j, (S.X₁.obj j).IsStrictlyLE b := by
          intro j
          rw [CochainComplex.isStrictlyLE_iff]
          intro i hi
          haveI : Mono S.f := hS.mono_f
          haveI : Mono (S.f.app j) := inferInstance
          haveI : Mono ((S.f.app j).f i) := inferInstance
          letI := hK.2.2 j
          exact IsZero.of_mono ((S.f.app j).f i)
            ((K.obj j).isZero_of_isStrictlyLE b i hi)
        have hSingle (q : ℤ) : IsIso (colimitComparison F S.X₁ q) :=
          supportedSingle_comparison_isIso F S.X₁ b q hLo hHi hRD
        have hQuotient (q : ℤ) : IsIso (colimitComparison F S.X₃ q) :=
          ih S.X₃ a r hQ (by dsimp [r]; omega) q
        letI := hSingle (p - 1 + 1)
        letI := hSingle (p - 1 + 1 + 1)
        letI := hQuotient (p - 1)
        letI := hQuotient (p - 1 + 1)
        have hh := colimitComparison_isIso_of_shortExact F S hS hcolim (p - 1)
        have hp : p - 1 + 1 = p := by omega
        rw [hp] at hh
        exact hh
  exact aux (b - a).toNat K a b hK rfl p

/-- Filtered finite-window comparison for a left exact functor. Computation on single
objects is supplied by injective resolutions and the ordinary right-derived comparisons;
shift and triangle compatibility are explicitly required of the chosen total-derived model. -/
theorem finiteWindow_colimitComparison_isIso
    [IsFiltered J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
    [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
    [PreservesFiniteLimits F]
    [(functor F).CommShift ℤ] [(functor F).IsTriangulated]
    (K : J ⥤ CochainComplex A ℤ) [HasColimit K]
    (a b p : ℤ) (hK : InFiniteWindow K a b)
    [HasColimit (K ⋙ homology F p)]
    (hRD : ∀ (q : ℕ) (D : J ⥤ A) [HasColimit D],
      IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F K p) :=
  finiteWindow_colimitComparison_isIso_of_triangulated F K a b p hK
    (fun q D => hRD q D)

end

end CategoryTheory.Functor.RightDerived.Cochain.FilteredColimit.Finite
