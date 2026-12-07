module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy

/-!
# Quasi-Isomorphism Criteria for Double-Complex Comparisons

The canonical axis-to-total maps are defined in `DoubleComplex/TotalComparison`.  This higher
leaf adds support and transverse-exactness hypotheses only where quasi-isomorphism conclusions
need them. The columnwise criterion uses induction on a finite outer-column interval,
then a finite window containing the three antidiagonals which determine homology in a fixed degree.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex

noncomputable section

universe u v

namespace HomologicalComplex₂

namespace Total.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (S : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)))
variable [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]

/-- Applying the canonical total maps to a short complex of double complexes.
Only the three totals involved need to exist. -/
noncomputable def obj : CategoryTheory.ShortComplex (CochainComplex C ℤ) :=
  CategoryTheory.ShortComplex.mk (total.map S.f (up ℤ)) (total.map S.g (up ℤ)) (by
    rw [← total.map_comp, S.zero]
    ext n p q h
    simp)

set_option backward.isDefEq.respectTransparency false in
/-- Retractions and sections at each bidegree induce an explicit degreewise splitting of the
short complex of totals. No compatibility of the chosen splittings with differentials is needed.
This is the short-exact-sequence step used in finite-column truncation arguments. -/
noncomputable def degreewiseSplitting
    (σ : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (n : ℤ) : ((obj S).map (eval C (up ℤ) n)).Splitting where
  r := S.X₂.totalDesc fun p q h ↦ (σ p q).r ≫ S.X₁.ιTotal (up ℤ) p q n h
  s := S.X₃.totalDesc fun p q h ↦ (σ p q).s ≫ S.X₂.ιTotal (up ℤ) p q n h
  f_r := by
    change _ = 𝟙 ((S.X₁.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_X₁,
      eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_f, eval_map,
      Category.assoc, ιTotal_map_assoc, ι_totalDesc, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_f, eval_map, Category.assoc,
      Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₁.ιTotal (up ℤ) p q n h) (σ p q).f_r
  s_g := by
    change _ = 𝟙 ((S.X₃.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_g, CategoryTheory.ShortComplex.map_X₃,
      eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_g, eval_map,
      Category.assoc, ι_totalDesc_assoc, ιTotal_map, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_g, eval_map, Category.assoc,
      Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₃.ιTotal (up ℤ) p q n h) (σ p q).s_g
  id := by
    change _ = 𝟙 ((S.X₂.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      CategoryTheory.ShortComplex.map_X₂, eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      eval_map, Preadditive.comp_add, Category.assoc,
      ι_totalDesc_assoc, ιTotal_map, ιTotal_map_assoc, ι_totalDesc, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      eval_map, Preadditive.add_comp, Category.assoc, Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₂.ιTotal (up ℤ) p q n h) (σ p q).id

variable {S}
variable {T : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ))}
variable [T.X₁.HasTotal (up ℤ)] [T.X₂.HasTotal (up ℤ)] [T.X₃.HasTotal (up ℤ)]

/-- The canonical comparison between totalized short complexes induced by a map of rows. -/
noncomputable def map (φ : S ⟶ T) : obj S ⟶ obj T where
  τ₁ := total.map φ.τ₁ (up ℤ)
  τ₂ := total.map φ.τ₂ (up ℤ)
  τ₃ := total.map φ.τ₃ (up ℤ)
  comm₁₂ := by
    change total.map φ.τ₁ (up ℤ) ≫ total.map T.f (up ℤ) =
      total.map S.f (up ℤ) ≫ total.map φ.τ₂ (up ℤ)
    rw [← total.map_comp, ← total.map_comp, φ.comm₁₂]
  comm₂₃ := by
    change total.map φ.τ₂ (up ℤ) ≫ total.map T.g (up ℤ) =
      total.map S.g (up ℤ) ≫ total.map φ.τ₃ (up ℤ)
    rw [← total.map_comp, ← total.map_comp, φ.comm₂₃]

end Total.ShortComplex

namespace Total.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Totalization preserves bidegreewise split short exact sequences.
This applies in particular to the rows of successive brutal column truncations. -/
theorem shortExact
    (S : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)))
    [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]
    (σ : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting) :
    (obj S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (degreewiseSplitting S σ n).shortExact)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The homological five-lemma step for an induction by finite column truncations.
Unlike a comparison certificate, the hypotheses here are the two short exact rows and the
quasi-isomorphisms of their end terms. -/
theorem quasiIso_middle_of_shortExact
    {R₁ R₂ : CategoryTheory.ShortComplex (CochainComplex C ℤ)} (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact)
    (hf : QuasiIso φ.τ₁) (hg : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  letI := hf
  letI := hg
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :=
    ComposableArrows.mk₄ (hR.δ (n - 1) n (by change n - 1 + 1 = n; omega))
      (homologyMap R.f n) (homologyMap R.g n) (hR.δ n (n + 1) rfl)
  have exact_row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :
      (row R hR).Exact :=
    ComposableArrows.exact_of_δ₀ (hR.homology_exact₁ (n - 1) n _).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀ (hR.homology_exact₂ n).exact_toComposableArrows
        (hR.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows)
  let ψ : row R₁ h₁ ⟶ row R₂ h₂ :=
    ComposableArrows.homMk₄ (homologyMap φ.τ₃ (n - 1)) (homologyMap φ.τ₁ n)
      (homologyMap φ.τ₂ n) (homologyMap φ.τ₃ n) (homologyMap φ.τ₁ (n + 1))
      (HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ (n - 1) n _)
      (by
        change homologyMap R₁.f n ≫ homologyMap φ.τ₂ n =
          homologyMap φ.τ₁ n ≫ homologyMap R₂.f n
        simp only [← homologyMap_comp, φ.comm₁₂])
      (by
        change homologyMap R₁.g n ≫ homologyMap φ.τ₃ n =
          homologyMap φ.τ₂ n ≫ homologyMap R₂.g n
        simp only [← homologyMap_comp, φ.comm₂₃])
      (HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ n (n + 1) rfl)
  exact CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (exact_row R₁ h₁) (exact_row R₂ h₂) ψ
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of short exact sequences of complexes which is a quasi-isomorphism
on the first two terms is a quasi-isomorphism on the cokernel term. -/
theorem quasiIso_right_of_shortExact
    {R₁ R₂ : CategoryTheory.ShortComplex (CochainComplex C ℤ)} (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact)
    (hf : QuasiIso φ.τ₁) (hg : QuasiIso φ.τ₂) : QuasiIso φ.τ₃ := by
  letI := hf
  letI := hg
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :=
    ComposableArrows.mk₄ (homologyMap R.f n) (homologyMap R.g n)
      (hR.δ n (n + 1) rfl) (homologyMap R.f (n + 1))
  have exact_row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :
      (row R hR).Exact :=
    ComposableArrows.exact_of_δ₀ (hR.homology_exact₂ n).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀ (hR.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows
        (hR.homology_exact₁ n (n + 1) rfl).exact_toComposableArrows)
  let ψ : row R₁ h₁ ⟶ row R₂ h₂ :=
    ComposableArrows.homMk₄ (homologyMap φ.τ₁ n) (homologyMap φ.τ₂ n)
      (homologyMap φ.τ₃ n) (homologyMap φ.τ₁ (n + 1)) (homologyMap φ.τ₂ (n + 1))
      (by
        change homologyMap R₁.f n ≫ homologyMap φ.τ₂ n =
          homologyMap φ.τ₁ n ≫ homologyMap R₂.f n
        simp only [← homologyMap_comp, φ.comm₁₂])
      (by
        change homologyMap R₁.g n ≫ homologyMap φ.τ₃ n =
          homologyMap φ.τ₂ n ≫ homologyMap R₂.g n
        simp only [← homologyMap_comp, φ.comm₂₃])
      (HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ n (n + 1) rfl)
      (by
        change homologyMap R₁.f (n + 1) ≫ homologyMap φ.τ₂ (n + 1) =
          homologyMap φ.τ₁ (n + 1) ≫ homologyMap R₂.f (n + 1)
        simp only [← homologyMap_comp, φ.comm₁₂])
  exact CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (exact_row R₁ h₁) (exact_row R₂ h₂) ψ
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)

/-- The induction step for a map between bidegreewise split short exact rows of double
complexes: if the two end total maps are quasi-isomorphisms, so is the middle total map. -/
theorem quasiIso_middle
    {S T : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ))}
    [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]
    [T.X₁.HasTotal (up ℤ)] [T.X₂.HasTotal (up ℤ)] [T.X₃.HasTotal (up ℤ)]
    (φ : S ⟶ T)
    (σS : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (σT : ∀ p q : ℤ,
      ((T.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (hf : QuasiIso (total.map φ.τ₁ (up ℤ)))
    (hg : QuasiIso (total.map φ.τ₃ (up ℤ))) :
    QuasiIso (total.map φ.τ₂ (up ℤ)) :=
  quasiIso_middle_of_shortExact (map φ) (shortExact S σS) (shortExact T σT) hf hg

end Total.ShortComplex

namespace Total.ColumnTruncation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A finite interval of outer columns suffices for existence of the total complex. -/
theorem hasTotal_of_bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i)) : A.HasTotal (up ℤ) := by
  classical
  intro n
  let F := A.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n
  let s : Set {ij : ℤ × ℤ | ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ij = n} :=
    {ij | a ≤ ij.1.1 ∧ ij.1.1 ≤ b}
  haveI : Finite s := by
    apply Finite.of_injective (fun i : s ↦
      (⟨i.1.1.1, i.2⟩ : Set.Icc a b))
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hij
    · have hi : i.1.1.1 + i.1.1.2 = n := i.1.2
      have hj : j.1.1.1 + j.1.1.2 = n := j.1.2
      have hp := congrArg Subtype.val hij
      dsimp at hp
      omega
  let G : s → C := fun i ↦ F i.1
  let c : Cofan F := Cofan.mk (∐ G) fun i ↦
    if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0
  refine HasColimit.mk ⟨c, Cofan.IsColimit.mk c
    (fun t ↦ Sigma.desc (f := G) fun i ↦ t.inj i.1) ?_ ?_⟩
  · intro t i
    by_cases hi : i ∈ s
    · change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫
        Sigma.desc (fun j : s ↦ t.inj j.1) = t.inj i
      rw [dif_pos hi, Sigma.ι_desc]
    · have hz : IsZero (F i) := (eval C (up ℤ) i.1.2).map_isZero
        (hA i.1.1 (by
          change ¬ (a ≤ i.1.1 ∧ i.1.1 ≤ b) at hi
          omega))
      exact hz.eq_of_src _ _
  · intro t m hm
    apply Sigma.hom_ext (f := G)
    intro i
    rw [Sigma.ι_desc]
    rcases i with ⟨i, hi⟩
    have hh := hm i
    change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫ m = t.inj i at hh
    rw [dif_pos hi] at hh
    exact hh

/-- The brutal tail in the outer direction, using Mathlib's canonical truncation. -/
abbrev obj (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.stupidTrunc (embeddingUpIntGE p)

theorem index_eq (p i : ℤ) (hi : p ≤ i) :
    (embeddingUpIntGE p).f (Int.toNat (i - p)) = i := by
  rw [embeddingUpIntGE_f]
  omega

/-- The canonical identification at a retained outer degree. -/
noncomputable def activeIso (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : p ≤ i) : (obj A p).X i ≅ A.X i :=
  A.stupidTruncXIso (embeddingUpIntGE p) (index_eq p i hi)

/-- A brutal tail has zero columns below its cutoff. -/
theorem isZero_X (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : i < p) : IsZero ((obj A p).X i) := by
  apply A.isZero_stupidTrunc_X (embeddingUpIntGE p) i
  simpa only [notMem_range_embeddingUpIntGE_iff] using hi

theorem d_active (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    {i j : ℤ} (hi : p ≤ i) (hj : p ≤ j) :
    (activeIso A p i hi).inv ≫ (obj A p).d i j ≫ (activeIso A p j hj).hom =
      A.d i j := by
  change (activeIso A p i hi).inv ≫
    ((A.restriction (embeddingUpIntGE p)).extend (embeddingUpIntGE p)).d i j ≫
      (activeIso A p j hj).hom = A.d i j
  rw [HomologicalComplex.extend_d_eq (K := A.restriction (embeddingUpIntGE p))
    (e := embeddingUpIntGE p) (index_eq p i hi) (index_eq p j hj)]
  rw [HomologicalComplex.restriction_d_eq (K := A) (e := embeddingUpIntGE p)
    (index_eq p i hi) (index_eq p j hj)]
  simp [activeIso, obj, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso]

/-- The inclusion of a brutal outer tail, identity on retained columns and zero elsewhere. -/
noncomputable def ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) : obj A p ⟶ A where
  f i := if hi : p ≤ i then (activeIso A p i hi).hom else 0
  comm' i j hij := by
    by_cases hi : p ≤ i
    · have hj : p ≤ j := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_epi (activeIso A p i hi).inv).1
      simpa only [Iso.inv_hom_id_assoc] using (d_active A p hi hj).symm
    · exact (isZero_X A p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Truncation of a double-complex map. -/
abbrev map {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) (p : ℤ) :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntGE p)

@[reassoc]
theorem map_active {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p i : ℤ) (hi : p ≤ i) :
    (map f p).f i ≫ (activeIso B p i hi).hom =
      (activeIso A p i hi).hom ≫ f.f i :=
  HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f (embeddingUpIntGE p)
    (index_eq p i hi)

@[reassoc]
theorem ι_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) : map f p ≫ ι B p = ι A p ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : p ≤ i
  · simpa only [comp_f, ι, dif_pos hi] using map_active f p i hi
  · exact (isZero_X A p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Projection onto the lowest column of a complex which vanishes below `p`. -/
noncomputable def π (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) :
    A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p) :=
  HomologicalComplex.mkHomToSingle (𝟙 (A.X p)) fun i hi ↦
    (hA i (by change i + 1 = p at hi; omega)).eq_of_src _ _

@[reassoc]
theorem π_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B)
    (p : ℤ) (hA : ∀ i : ℤ, i < p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p → IsZero (B.X i)) :
    f ≫ π B p hB = π A p hA ≫
      (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map (f.f p) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    simp [π, mkHomToSingle_f, single_map_f_self,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  · exact (isZero_single_obj_X (up ℤ) p (B.X p) i hi).eq_of_tgt _ _

theorem ι_π (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) : ι A (p + 1) ≫ π A p hA = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    exact (isZero_X A (p + 1) p (by omega)).eq_of_src _ _
  · exact (isZero_single_obj_X (up ℤ) p (A.X p) i hi).eq_of_tgt _ _

/-- Removing the lowest column gives a canonical short complex. -/
noncomputable def shortComplex (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) :
    CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)) :=
  CategoryTheory.ShortComplex.mk (ι A (p + 1)) (π A p hA) (ι_π A p hA)

/-- The map of lowest-column short complexes induced by a double-complex map. -/
noncomputable def shortComplexMap {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) (hA : ∀ i : ℤ, i < p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p → IsZero (B.X i)) :
    shortComplex A p hA ⟶ shortComplex B p hB where
  τ₁ := map f (p + 1)
  τ₂ := f
  τ₃ := (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map (f.f p)
  comm₁₂ := ι_naturality f (p + 1)
  comm₂₃ := π_naturality f p hA hB

/-- Each outer degree of the lowest-column sequence splits by its canonical term
identifications. These are maps of inner complexes. -/
noncomputable def outerSplitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) (i : ℤ) :
    ((shortComplex A p hA).map (eval (CochainComplex C ℤ) (up ℤ) i)).Splitting := by
  classical
  by_cases hi : i < p
  · refine { r := 0, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    · exact (isZero_X A (p + 1) i (by omega)).eq_of_src _ _
    · exact (isZero_single_obj_X (up ℤ) p (A.X p) i (ne_of_lt hi)).eq_of_src _ _
    · exact (hA i hi).eq_of_src _ _
  by_cases he : i = p
  · subst i
    refine { r := 0, s := (singleObjXSelf (up ℤ) p (A.X p)).hom, f_r := ?_, s_g := ?_, id := ?_ }
    · exact (isZero_X A (p + 1) p (by omega)).eq_of_src _ _
    · change (singleObjXSelf (up ℤ) p (A.X p)).hom ≫ (π A p hA).f p =
        𝟙 (((HomologicalComplex.single (CochainComplex C ℤ) (up ℤ) p).obj (A.X p)).X p)
      simp only [π, mkHomToSingle_f, Category.id_comp]
      exact (singleObjXSelf (up ℤ) p (A.X p)).hom_inv_id
    · change (0 : A.X p ⟶ (obj A (p + 1)).X p) ≫ (ι A (p + 1)).f p +
        (π A p hA).f p ≫ (singleObjXSelf (up ℤ) p (A.X p)).hom = 𝟙 (A.X p)
      simp [π, mkHomToSingle_f]
  have hi : p < i := by omega
  have hip : p + 1 ≤ i := by omega
  refine { r := (activeIso A (p + 1) i hip).inv, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
  · change (ι A (p + 1)).f i ≫ (activeIso A (p + 1) i hip).inv =
      𝟙 ((obj A (p + 1)).X i)
    simp [ι, hip]
  · exact (isZero_single_obj_X (up ℤ) p (A.X p) i (ne_of_gt hi)).eq_of_src _ _
  · change (activeIso A (p + 1) i hip).inv ≫ (ι A (p + 1)).f i +
      (π A p hA).f i ≫ (0 : _ ⟶ A.X i) = 𝟙 (A.X i)
    simp [ι, hip]

/-- The splitting required by totalization is obtained by evaluating the explicit outer
splitting, without choosing a splitting of an exact sequence. -/
noncomputable def splitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) (i q : ℤ) :
    (((shortComplex A p hA).map (eval (CochainComplex C ℤ) (up ℤ) i)).map
      (eval C (up ℤ) q)).Splitting :=
  (outerSplitting A p hA i).map (eval C (up ℤ) q)

/-- An upper column bound is preserved by a brutal tail. -/
theorem bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i)) :
    ∀ i : ℤ, i < p ∨ b < i → IsZero ((obj A p).X i) := by
  intro i hi
  by_cases hip : p ≤ i
  · exact (hA i (Or.inr (hi.resolve_left (not_lt_of_ge hip)))).of_iso
      (activeIso A p i hip)
  · exact isZero_X A p i (lt_of_not_ge hip)

/-- Truncation preserves a columnwise quasi-isomorphism. -/
theorem quasiIso_column {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) (hf : ∀ i : ℤ, QuasiIso (f.f i)) (i : ℤ) :
    QuasiIso ((map f p).f i) := by
  by_cases hi : p ≤ i
  · letI := hf i
    haveI : QuasiIso ((map f p).f i ≫ (activeIso B p i hi).hom) := by
      rw [map_active]
      infer_instance
    exact quasiIso_of_comp_right _ (activeIso B p i hi).hom
  · haveI := (isZero_X A p i (lt_of_not_ge hi)).isIso
      (isZero_X B p i (lt_of_not_ge hi)) ((map f p).f i)
    infer_instance

/-- Finite support on each antidiagonal is enough for existence of the total. -/
theorem hasTotal_of_finiteSupport (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hA : AntidiagonalSupport.Finite A) : A.HasTotal (up ℤ) := by
  classical
  intro n
  let F := A.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n
  let s : Set {ij : ℤ × ℤ | ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ij = n} :=
    {ij | ij.1.1 ∈ A.antidiagonalSupport n}
  haveI : Finite (A.antidiagonalSupport n) := (hA n).to_subtype
  haveI : Finite s := by
    apply Finite.of_injective (fun i : s ↦
      (⟨i.1.1.1, i.2⟩ : A.antidiagonalSupport n))
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hij
    · have hi : i.1.1.1 + i.1.1.2 = n := i.1.2
      have hj : j.1.1.1 + j.1.1.2 = n := j.1.2
      have hp := congrArg Subtype.val hij
      dsimp at hp
      omega
  let G : s → C := fun i ↦ F i.1
  let c : Cofan F := Cofan.mk (∐ G) fun i ↦
    if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0
  refine HasColimit.mk ⟨c, Cofan.IsColimit.mk c
    (fun t ↦ Sigma.desc (f := G) fun i ↦ t.inj i.1) ?_ ?_⟩
  · intro t i
    by_cases hi : i ∈ s
    · change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫
        Sigma.desc (fun j : s ↦ t.inj j.1) = t.inj i
      rw [dif_pos hi, Sigma.ι_desc]
    · have hq : i.1.2 = n - i.1.1 := by
        have h : i.1.1 + i.1.2 = n := i.2
        omega
      have hz : IsZero (F i) := by
        change IsZero ((A.X i.1.1).X i.1.2)
        rw [hq]
        change ¬ ¬ IsZero ((A.X i.1.1).X (n - i.1.1)) at hi
        exact not_not.mp hi
      exact hz.eq_of_src _ _
  · intro t m hm
    apply Sigma.hom_ext (f := G)
    intro i
    rw [Sigma.ι_desc]
    rcases i with ⟨i, hi⟩
    have hh := hm i
    change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫ m = t.inj i at hh
    rw [dif_pos hi] at hh
    exact hh

/-- Uniform upper bounds in both directions supply the total using finite coproducts. -/
theorem hasTotal_of_upperBounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a b : ℤ)
    (h₁ : ∀ p : ℤ, a < p → IsZero (A.X p))
    (h₂ : ∀ p q : ℤ, b < q → IsZero ((A.X p).X q)) : A.HasTotal (up ℤ) :=
  hasTotal_of_finiteSupport A (AntidiagonalSupport.Finite.of_upperBounds a b h₁ h₂)

/-- A brutal tail preserves finite antidiagonal support. -/
theorem finiteSupport (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : AntidiagonalSupport.Finite A) : AntidiagonalSupport.Finite (obj A p) := by
  intro n
  apply (hA n).subset
  intro i hi hz
  by_cases hip : p ≤ i
  · exact hi (hz.of_iso ((eval C (up ℤ) (n - i)).mapIso (activeIso A p i hip)))
  · exact hi ((eval C (up ℤ) (n - i)).map_isZero
      (isZero_X A p i (lt_of_not_ge hip)))

namespace Prefix

/-- The brutal quotient retaining the outer columns at most `p`. -/
abbrev obj (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.stupidTrunc (embeddingUpIntLE p)

theorem index_eq (p i : ℤ) (hi : i ≤ p) :
    (embeddingUpIntLE p).f (Int.toNat (p - i)) = i := by
  rw [embeddingUpIntLE_f]
  omega

noncomputable def activeIso (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : i ≤ p) : (obj A p).X i ≅ A.X i :=
  A.stupidTruncXIso (embeddingUpIntLE p) (index_eq p i hi)

theorem isZero_X (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : p < i) : IsZero ((obj A p).X i) := by
  apply A.isZero_stupidTrunc_X (embeddingUpIntLE p) i
  simpa only [notMem_range_embeddingUpIntLE_iff] using hi

theorem d_active (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    {i j : ℤ} (hi : i ≤ p) (hj : j ≤ p) :
    (activeIso A p i hi).inv ≫ (obj A p).d i j ≫ (activeIso A p j hj).hom =
      A.d i j := by
  change (activeIso A p i hi).inv ≫
    ((A.restriction (embeddingUpIntLE p)).extend (embeddingUpIntLE p)).d i j ≫
      (activeIso A p j hj).hom = A.d i j
  rw [HomologicalComplex.extend_d_eq (K := A.restriction (embeddingUpIntLE p))
    (e := embeddingUpIntLE p) (index_eq p i hi) (index_eq p j hj)]
  rw [HomologicalComplex.restriction_d_eq (K := A) (e := embeddingUpIntLE p)
    (index_eq p i hi) (index_eq p j hj)]
  simp [activeIso, obj, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso]

/-- The canonical quotient to a brutal prefix. -/
noncomputable def π (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) : A ⟶ obj A p where
  f i := if hi : i ≤ p then (activeIso A p i hi).inv else 0
  comm' i j hij := by
    by_cases hj : j ≤ p
    · have hi : i ≤ p := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_mono (activeIso A p j hj).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using d_active A p hi hj
    · exact (isZero_X A p j (lt_of_not_ge hj)).eq_of_tgt _ _

abbrev map {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) (p : ℤ) :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntLE p)

@[reassoc]
theorem map_active {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p i : ℤ) (hi : i ≤ p) :
    (map f p).f i ≫ (activeIso B p i hi).hom =
      (activeIso A p i hi).hom ≫ f.f i :=
  HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f (embeddingUpIntLE p)
    (index_eq p i hi)

@[reassoc]
theorem π_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) : f ≫ π B p = π A p ≫ map f p := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i ≤ p
  · change f.f i ≫ (if hi : i ≤ p then (activeIso B p i hi).inv else 0) =
      (if hi : i ≤ p then (activeIso A p i hi).inv else 0) ≫ (map f p).f i
    rw [dif_pos hi, dif_pos hi]
    apply (cancel_mono (activeIso B p i hi).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, map_active,
      Iso.inv_hom_id_assoc]
  · exact (isZero_X B p i (lt_of_not_ge hi)).eq_of_tgt _ _

theorem quasiIso_column {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) (hf : ∀ i : ℤ, QuasiIso (f.f i)) (i : ℤ) :
    QuasiIso ((map f p).f i) := by
  by_cases hi : i ≤ p
  · letI := hf i
    haveI : QuasiIso ((map f p).f i ≫ (activeIso B p i hi).hom) := by
      rw [map_active]
      infer_instance
    exact quasiIso_of_comp_right _ (activeIso B p i hi).hom
  · haveI := (isZero_X A p i (lt_of_not_ge hi)).isIso
      (isZero_X B p i (lt_of_not_ge hi)) ((map f p).f i)
    infer_instance

end Prefix

/-- A total map is invertible in degree `n` when its summand maps on that antidiagonal
are invertible. The inverse is the coproduct of their unique inverses. -/
noncomputable def componentIso
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]
    (f : A ⟶ B) (n : ℤ)
    (hf : ∀ p q : ℤ, p + q = n → IsIso ((f.f p).f q)) :
    (A.total (up ℤ)).X n ≅ (B.total (up ℤ)).X n where
  hom := (total.map f (up ℤ)).f n
  inv := B.totalDesc fun p q h ↦ by
    letI := hf p q h
    exact inv ((f.f p).f q) ≫ A.ιTotal (up ℤ) p q n h
  hom_inv_id := by
    apply total.hom_ext
    intro p q h
    letI := hf p q h
    simp only [Category.assoc, ιTotal_map_assoc, ι_totalDesc]
    simp
  inv_hom_id := by
    apply total.hom_ext
    intro p q h
    letI := hf p q h
    simp only [Category.assoc, ι_totalDesc_assoc, ιTotal_map]
    simp

/-- Three adjacent degreewise isomorphisms give a quasi-isomorphism in the middle degree. -/
theorem quasiIsoAt_of_three_isIso {K L : CochainComplex C ℤ} (g : K ⟶ L) (n : ℤ)
    (h₁ : IsIso (g.f (n - 1))) (h₂ : IsIso (g.f n)) (h₃ : IsIso (g.f (n + 1))) :
    QuasiIsoAt g n := by
  letI := h₁
  letI := h₂
  letI := h₃
  rw [quasiIsoAt_iff' g (n - 1) n (n + 1) (by simp) (by simp)]
  let φ := (shortComplexFunctor' C (up ℤ) (n - 1) n (n + 1)).map g
  letI : IsIso φ.τ₁ := by change IsIso (g.f (n - 1)); exact h₁
  letI : IsIso φ.τ₂ := by change IsIso (g.f n); exact h₂
  letI : IsIso φ.τ₃ := by change IsIso (g.f (n + 1)); exact h₃
  letI : IsIso φ := CategoryTheory.ShortComplex.isIso_of_isIso _
  infer_instance

/-- Discarding columns below a cutoff is invisible in degree `n` if the three relevant
antidiagonals have no nonzero terms in the discarded columns. -/
theorem ι_quasiIsoAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a n : ℤ)
    [A.HasTotal (up ℤ)] [(obj A a).HasTotal (up ℤ)]
    (hz : ∀ k : ℤ, k = n - 1 ∨ k = n ∨ k = n + 1 →
      ∀ i : ℤ, i < a → IsZero ((A.X i).X (k - i))) :
    QuasiIsoAt (total.map (ι A a) (up ℤ)) n := by
  have h (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1) :
      IsIso ((total.map (ι A a) (up ℤ)).f k) := by
    apply (componentIso (ι A a) k _).isIso_hom
    intro i q hiq
    by_cases hi : a ≤ i
    · change IsIso ((if hi : a ≤ i then (activeIso A a i hi).hom else 0).f q)
      rw [dif_pos hi]
      infer_instance
    · apply ((eval C (up ℤ) q).map_isZero (isZero_X A a i (lt_of_not_ge hi))).isIso
      have hq : q = k - i := by omega
      simpa only [hq] using hz k hk i (lt_of_not_ge hi)
  exact quasiIsoAt_of_three_isIso _ n (h _ (Or.inl rfl))
    (h _ (Or.inr (Or.inl rfl))) (h _ (Or.inr (Or.inr rfl)))

/-- Discarding columns above a cutoff is likewise invisible on three supported antidiagonals. -/
theorem π_quasiIsoAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (b n : ℤ)
    [A.HasTotal (up ℤ)] [(Prefix.obj A b).HasTotal (up ℤ)]
    (hz : ∀ k : ℤ, k = n - 1 ∨ k = n ∨ k = n + 1 →
      ∀ i : ℤ, b < i → IsZero ((A.X i).X (k - i))) :
    QuasiIsoAt (total.map (Prefix.π A b) (up ℤ)) n := by
  have h (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1) :
      IsIso ((total.map (Prefix.π A b) (up ℤ)).f k) := by
    apply (componentIso (Prefix.π A b) k _).isIso_hom
    intro i q hiq
    by_cases hi : i ≤ b
    · change IsIso ((if hi : i ≤ b then (Prefix.activeIso A b i hi).inv else 0).f q)
      rw [dif_pos hi]
      infer_instance
    · apply IsZero.isIso _ ((eval C (up ℤ) q).map_isZero
        (Prefix.isZero_X A b i (lt_of_not_ge hi)))
      have hq : q = k - i := by omega
      simpa only [hq] using hz k hk i (lt_of_not_ge hi)
  exact quasiIsoAt_of_three_isIso _ n (h _ (Or.inl rfl))
    (h _ (Or.inr (Or.inl rfl))) (h _ (Or.inr (Or.inr rfl)))

/-- A two-sided brutal window is supported in its prescribed column interval. -/
theorem window_bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a b : ℤ) :
    ∀ i : ℤ, i < a ∨ b < i → IsZero ((Prefix.obj (obj A a) b).X i) := by
  intro i hi
  by_cases hib : i ≤ b
  · exact (isZero_X A a i (hi.resolve_right (not_lt_of_ge hib))).of_iso
      (Prefix.activeIso (obj A a) b i hib)
  · exact Prefix.isZero_X (obj A a) b i (lt_of_not_ge hib)

end Total.ColumnTruncation

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Total.ColumnTruncation

/-- Inclusion of two brutal tails. On a retained column it is the canonical
identification with the original column, followed by the inverse identification. -/
noncomputable def inclusion (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (a b : ℤ) (hab : b ≤ a) : obj A a ⟶ obj A b where
  f i := if hi : a ≤ i then
    (activeIso A a i hi).hom ≫ (activeIso A b i (hab.trans hi)).inv else 0
  comm' i j hij := by
    by_cases hi : a ≤ i
    · have hj : a ≤ j := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_epi (activeIso A a i hi).inv).1
      apply (cancel_mono (activeIso A b j (hab.trans hj)).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id] using
        (d_active A b (hab.trans hi) (hab.trans hj)).trans (d_active A a hi hj).symm
    · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

@[reassoc]
theorem inclusion_ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (a b : ℤ) (hab : b ≤ a) : inclusion A a b hab ≫ ι A b = ι A a := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : a ≤ i
  · simp [inclusion, ι, hi, hab.trans hi]
  · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

@[reassoc]
theorem inclusion_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (a b : ℤ) (hab : b ≤ a) :
    map f a ≫ inclusion B a b hab = inclusion A a b hab ≫ map f b := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : a ≤ i
  · dsimp only [comp_f, inclusion]
    rw [dif_pos hi, dif_pos hi]
    apply (cancel_mono (activeIso B b i (hab.trans hi)).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      map_active_assoc, map_active, Iso.inv_hom_id_assoc]
  · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

end Total.ColumnTruncation

namespace Total.NonpositiveTelescope

/-! The construction works for arbitrary double complexes with countable coproducts.
When the positive outer columns vanish, `window_bounds` makes these tails finite
windows `[-N,0]`. No exactness of countable coproducts or sequential colimits is used. -/

/-- The `N`th tail; for a nonpositive double complex this is the window `[-N,0]`. -/
abbrev window (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :=
  ColumnTruncation.obj A (-(N : ℤ))

theorem window_bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hA : ∀ i : ℤ, 0 < i → IsZero (A.X i)) (N : ℕ) :
    ∀ i : ℤ, i < -(N : ℤ) ∨ 0 < i → IsZero ((window A N).X i) := by
  intro i hi
  by_cases hip : -(N : ℤ) ≤ i
  · exact (hA i (hi.resolve_left (not_lt_of_ge hip))).of_iso
      (ColumnTruncation.activeIso A (-(N : ℤ)) i hip)
  · exact ColumnTruncation.isZero_X A (-(N : ℤ)) i (lt_of_not_ge hip)

/-- Finite-window totals already exist with the finite coproducts of an abelian category. -/
theorem window_hasTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hA : ∀ i : ℤ, 0 < i → IsZero (A.X i)) (N : ℕ) :
    (window A N).HasTotal (up ℤ) :=
  ColumnTruncation.hasTotal_of_bounds _ (-(N : ℤ)) 0 (window_bounds A hA N)

/-- The neighboring window inclusion. -/
noncomputable def step (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    window A N ⟶ window A (N + 1) :=
  ColumnTruncation.inclusion A (-(N : ℤ)) (-((N + 1 : ℕ) : ℤ)) (by omega)

@[reassoc]
theorem step_ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    step A N ≫ ColumnTruncation.ι A (-((N + 1 : ℕ) : ℤ)) =
      ColumnTruncation.ι A (-(N : ℤ)) :=
  ColumnTruncation.inclusion_ι _ _ _ _

variable [HasCountableCoproducts C]

/-- All the antidiagonal coproducts are countable. This instance is local to
this construction; finite-window existence itself needs only finite coproducts. -/
local instance hasTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    A.HasTotal (up ℤ) := fun _ ↦ inferInstance

/-- The finite-window total complexes. -/
abbrev windowTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :=
  (window A N).total (up ℤ)

/-- The countable coproduct of the window totals, in cochain complexes. -/
abbrev sum (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : CochainComplex C ℤ :=
  ∐ (windowTotal A)

/-- Coproduct injection of the `N`th window total. -/
noncomputable abbrev inj (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    windowTotal A N ⟶ sum A := Sigma.ι (windowTotal A) N

/-- The degreewise coproduct universal property, inherited from evaluation. -/
noncomputable def sumIsColimit (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    IsColimit (Cofan.mk ((sum A).X n) (fun N ↦ (inj A N).f n)) :=
  isColimitOfHasCoproductOfPreservesColimit (eval C (up ℤ) n) (windowTotal A)

/-- Descend a family of degreewise maps from the window sum. -/
noncomputable def descAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} (f : ∀ N, (windowTotal A N).X n ⟶ Y) : (sum A).X n ⟶ Y :=
  Cofan.IsColimit.desc (sumIsColimit A n) f

@[reassoc (attr := simp)]
theorem inj_descAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} (f : ∀ N, (windowTotal A N).X n ⟶ Y) (N : ℕ) :
    (inj A N).f n ≫ descAt A n f = f N :=
  Cofan.IsColimit.fac (sumIsColimit A n) f N

theorem sum_hom_ext (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} {f g : (sum A).X n ⟶ Y}
    (h : ∀ N, (inj A N).f n ≫ f = (inj A N).f n ≫ g) : f = g := by
  apply (sumIsColimit A n).hom_ext
  intro N
  exact h N.as

/-- Shift to the neighboring window, as a map of complexes. -/
noncomputable def shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : sum A ⟶ sum A :=
  Sigma.desc fun N ↦ total.map (step A N) (up ℤ) ≫ inj A (N + 1)

/-- The first telescope arrow is precisely identity minus shift. -/
noncomputable def delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : sum A ⟶ sum A :=
  𝟙 _ - shift A

/-- The canonical map from all windows to the original coproduct total. -/
noncomputable def toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    sum A ⟶ A.total (up ℤ) :=
  Sigma.desc fun N ↦ total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ)

@[reassoc (attr := simp)]
theorem inj_shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ shift A = total.map (step A N) (up ℤ) ≫ inj A (N + 1) :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
theorem inj_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ toTotal A = total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ) :=
  Sigma.ι_desc _ _

@[reassoc]
theorem inj_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ delta A = inj A N - total.map (step A N) (up ℤ) ≫ inj A (N + 1) := by
  simp [delta, Preadditive.comp_sub]

theorem delta_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    delta A ≫ toTotal A = 0 := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_delta_assoc, Preadditive.sub_comp, inj_toTotal,
    Category.assoc, inj_toTotal, ← total.map_comp, step_ι, sub_self, comp_zero]

/-- The telescope short complex; its exactness is a conclusion, not input data. -/
noncomputable def shortComplex (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    CategoryTheory.ShortComplex (CochainComplex C ℤ) :=
  CategoryTheory.ShortComplex.mk (delta A) (toTotal A) (delta_toTotal A)

/-- The functorial map on the window sums. -/
noncomputable def sumMap {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) :
    sum A ⟶ sum B :=
  Sigma.desc fun N ↦ total.map (ColumnTruncation.map f (-(N : ℤ))) (up ℤ) ≫ inj B N

@[reassoc (attr := simp)]
theorem inj_sumMap {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) (N : ℕ) :
    inj A N ≫ sumMap f =
      total.map (ColumnTruncation.map f (-(N : ℤ))) (up ℤ) ≫ inj B N :=
  Sigma.ι_desc _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coproduct step of the telescope comparison needs only exact countable
coproducts and the quasi-isomorphisms of the specified window maps. -/
theorem quasiIso_sumMap [CountableAB4 C]
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B)
    (hf : ∀ N : ℕ,
      QuasiIso (total.map (ColumnTruncation.map f (-(N : ℤ))) (up ℤ))) :
    QuasiIso (sumMap f) := by
  have he : sumMap f = Limits.Sigma.map (f := windowTotal A) (g := windowTotal B)
      (fun N : ℕ ↦ total.map (ColumnTruncation.map f (-(N : ℤ))) (up ℤ)) := by
    apply Sigma.hom_ext
    intro N
    rw [Limits.Sigma.ι_map]
    exact inj_sumMap f N
  rw [he]
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let S := Discrete.functor (windowTotal A)
  let T := Discrete.functor (windowTotal B)
  let φ : S ⟶ T := Discrete.natTrans
    (fun N ↦ total.map (ColumnTruncation.map f (-(N.as : ℤ))) (up ℤ))
  let g := Functor.whiskerRight φ (homologyFunctor C (up ℤ) i)
  haveI : ∀ N, IsIso (g.app N) := fun N ↦ by
    letI := hf N.as
    change IsIso (homologyMap
      (total.map (ColumnTruncation.map f (-(N.as : ℤ))) (up ℤ)) i)
    infer_instance
  haveI : IsIso g := NatIso.isIso_of_isIso_app g
  haveI : IsIso (colim.map g) := inferInstance
  change IsIso (homologyMap (colim.map φ) i)
  have he : homologyMap (colim.map φ) i =
      (homologyColimitIso S i).inv ≫ colim.map g ≫ (homologyColimitIso T i).hom := by
    apply (cancel_epi (homologyColimitIso S i).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    apply colimit.hom_ext
    intro N
    simp only [colimit.ι_map_assoc, Functor.whiskerRight_app,
      homologyColimitIso_hom_ι, homologyColimitIso_hom_ι_assoc,
      ← homologyMap_comp, colimit.ι_map]
    exact homologyMap_comp (φ.app N) (colimit.ι T N) i
  rw [he]
  infer_instance

@[simp]
theorem sumMap_id (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    sumMap (𝟙 A) = 𝟙 (sum A) := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_sumMap, ColumnTruncation.map, stupidTruncMap_id,
    total.map_id, Category.id_comp, Category.comp_id]

@[simp]
theorem sumMap_comp {A B D : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (g : B ⟶ D) : sumMap (f ≫ g) = sumMap f ≫ sumMap g := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_sumMap, inj_sumMap_assoc, Category.assoc,
    ColumnTruncation.map, stupidTruncMap_comp, total.map_comp]

@[reassoc]
theorem shift_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) :
    shift A ≫ sumMap f = sumMap f ≫ shift B := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_shift_assoc, Category.assoc, inj_sumMap, inj_sumMap_assoc,
    inj_shift, ← total.map_comp_assoc]
  simp only [step, ColumnTruncation.inclusion_naturality]

@[reassoc]
theorem delta_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) :
    delta A ≫ sumMap f = sumMap f ≫ delta B := by
  simp only [delta, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, shift_naturality]

@[reassoc]
theorem toTotal_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) :
    toTotal A ≫ total.map f (up ℤ) = sumMap f ≫ toTotal B := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_toTotal_assoc, inj_sumMap_assoc, Category.assoc, inj_toTotal,
    ← total.map_comp, ColumnTruncation.ι_naturality]

/-- Naturality of the whole telescope short complex. -/
noncomputable def shortComplexMap {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) : shortComplex A ⟶ shortComplex B where
  τ₁ := sumMap f
  τ₂ := sumMap f
  τ₃ := total.map f (up ℤ)
  comm₁₂ := (delta_naturality f).symm
  comm₂₃ := (toTotal_naturality f).symm

/-- The first window containing outer column `p`. Positive columns already occur in
window zero. This convention also gives a telescope for double complexes without bounds. -/
def birth (p : ℤ) : ℕ := (-p).toNat

theorem birth_le_iff (p : ℤ) (N : ℕ) : birth p ≤ N ↔ -(N : ℤ) ≤ p := by
  simp only [birth, Int.toNat_le]
  omega

theorem birth_active (p : ℤ) : -((birth p : ℕ) : ℤ) ≤ p :=
  (birth_le_iff p (birth p)).mp le_rfl

/-- Insert a bidegree into the `N`th summand of the window sum, or zero if it
has not yet appeared. This is the summand formula for all degreewise splitting maps. -/
noncomputable def liftTerm (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) : (A.X p).X q ⟶ (sum A).X n :=
  if hp : -(N : ℤ) ≤ p then
    (ColumnTruncation.activeIso A (-(N : ℤ)) p hp).inv.f q ≫
      (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n
  else 0

/-- Each bidegree is sent to its first window. This section need not commute
with differentials, which is why the splitting is asserted degreewise. -/
noncomputable def sectionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ (sum A).X n :=
  A.totalDesc fun p q h ↦ liftTerm A n p q h (birth p)

/-- Explicit finite-sum retraction of `id - shift` in degree `n`:
on the `(p,q)` term of window `N` it is minus the sum of the same term
in windows `birth p, …, N-1`. -/
noncomputable def retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (sum A).X n ⟶ (sum A).X n :=
  descAt A n fun N ↦ (window A N).totalDesc fun p q h ↦
    ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫
      ∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j

@[reassoc (attr := simp)]
theorem inj_toTotal_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (toTotal A).f n =
      (total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_toTotal A N)

@[reassoc (attr := simp)]
theorem inj_shift_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (shift A).f n =
      (total.map (step A N) (up ℤ)).f n ≫ (inj A (N + 1)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_shift A N)

@[reassoc]
theorem inj_delta_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (delta A).f n = (inj A N).f n -
      (total.map (step A N) (up ℤ)).f n ≫ (inj A (N + 1)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_delta A N)

@[reassoc]
theorem term_retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) :
    (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n ≫ retractionAt A n =
      ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫
        ∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j := by
  simp only [retractionAt, inj_descAt, ι_totalDesc]

@[reassoc]
theorem term_liftTerm (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) :
    ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫ liftTerm A n p q h N =
      (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n := by
  by_cases hp : -(N : ℤ) ≤ p
  · simp only [liftTerm, dif_pos hp, ColumnTruncation.ι, Category.assoc]
    rw [← comp_f_assoc, Iso.hom_inv_id]
    simp
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

@[reassoc]
theorem liftTerm_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (toTotal A).f n = A.ιTotal (up ℤ) p q n h := by
  simp only [liftTerm, dif_pos hp, Category.assoc, inj_toTotal_f, ιTotal_map]
  simp only [ColumnTruncation.ι, dif_pos hp, ← comp_f_assoc,
    Iso.inv_hom_id, id_f, Category.id_comp]

@[reassoc]
theorem liftTerm_shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (shift A).f n = liftTerm A n p q h (N + 1) := by
  have hp' : -((N + 1 : ℕ) : ℤ) ≤ p := by omega
  simp only [liftTerm, dif_pos hp, dif_pos hp', Category.assoc, inj_shift_f,
    ιTotal_map_assoc, step, ColumnTruncation.inclusion]
  simp only [comp_f, Category.assoc]
  rw [← comp_f_assoc, Iso.inv_hom_id]
  simp only [id_f, Category.id_comp]

@[reassoc]
theorem liftTerm_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (delta A).f n =
      liftTerm A n p q h N - liftTerm A n p q h (N + 1) := by
  simp only [delta, sub_f_apply, id_f, Preadditive.comp_sub,
    Category.comp_id, liftTerm_shift A n p q h N hp]

/-- The finite-sum formula telescopes after composing with the first arrow. -/
theorem sum_liftTerm_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    (∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j) ≫ (delta A).f n =
      liftTerm A n p q h N - liftTerm A n p q h (birth p) := by
  rw [Preadditive.sum_comp]
  calc
    _ = ∑ j ∈ Finset.Ico (birth p) N,
        (liftTerm A n p q h (j + 1) - liftTerm A n p q h j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Preadditive.neg_comp, liftTerm_delta A n p q h j
        ((birth_le_iff p j).mp (Finset.mem_Ico.mp hj).1)]
      abel
    _ = _ := Finset.sum_Ico_sub _ ((birth_le_iff p N).mpr hp)

/-- The explicit degreewise section is a right inverse of the telescope augmentation. -/
theorem sectionAt_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    sectionAt A n ≫ (toTotal A).f n = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  simp only [sectionAt, ι_totalDesc_assoc, liftTerm_toTotal A n p q h _ (birth_active p),
    Category.comp_id]

/-- The explicit finite-sum retraction is a left inverse of `id - shift`. -/
theorem delta_retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (delta A).f n ≫ retractionAt A n = 𝟙 _ := by
  apply sum_hom_ext A n
  intro N
  apply total.hom_ext
  intro p q h
  by_cases hp : -(N : ℤ) ≤ p
  · have hc : ((step A N).f p).f q ≫
        ((ColumnTruncation.ι A (-((N + 1 : ℕ) : ℤ))).f p).f q =
        ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q :=
      congrArg (fun f ↦ (f.f p).f q) (step_ι A N)
    simp only [inj_delta_f_assoc, Preadditive.comp_sub, Preadditive.sub_comp,
      term_retractionAt, Category.assoc, ιTotal_map_assoc,
      term_retractionAt, Category.comp_id]
    rw [← Category.assoc, hc,
      Finset.sum_Ico_succ_top ((birth_le_iff p N).mpr hp), ← Preadditive.comp_sub]
    convert term_liftTerm A n p q h N using 1 <;> congr 1 <;> abel
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

/-- The complementary splitting identity, proved termwise by telescoping finite sums. -/
theorem retractionAt_delta_add_toTotal_sectionAt
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    retractionAt A n ≫ (delta A).f n + (toTotal A).f n ≫ sectionAt A n = 𝟙 _ := by
  apply sum_hom_ext A n
  intro N
  apply total.hom_ext
  intro p q h
  by_cases hp : -(N : ℤ) ≤ p
  · simp only [Preadditive.comp_add, term_retractionAt_assoc, Category.assoc,
      sum_liftTerm_delta A n p q h N hp, inj_toTotal_f_assoc, ιTotal_map_assoc,
      sectionAt, ι_totalDesc, Category.comp_id]
    rw [Preadditive.comp_sub, sub_add_cancel, term_liftTerm]
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

/-- An explicit degreewise splitting, using no choice of exactness or of complements. -/
noncomputable def degreewiseSplitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    ((shortComplex A).map (eval C (up ℤ) n)).Splitting where
  r := retractionAt A n
  s := sectionAt A n
  f_r := delta_retractionAt A n
  s_g := sectionAt_toTotal A n
  id := retractionAt_delta_add_toTotal_sectionAt A n

/-- The telescope is degreewise split short exact. In particular no exactness
of sequential colimits, coproduct exactness, or bound in the inner direction is required. -/
theorem shortExact (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    (shortComplex A).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (degreewiseSplitting A n).shortExact)

/-- Exact countable coproducts assemble quasi-isomorphisms on all brutal tails
into a quasi-isomorphism on the unbounded coproduct totals. The comparison is
`total.map f`, as witnessed by the natural telescope short complex; no new
comparison map or sequential-colimit exactness hypothesis is needed. -/
theorem quasiIso_of_windows [CountableAB4 C]
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B)
    (hf : ∀ N : ℕ,
      QuasiIso (total.map (ColumnTruncation.map f (-(N : ℤ))) (up ℤ))) :
    QuasiIso (total.map f (up ℤ)) :=
  Total.ShortComplex.quasiIso_right_of_shortExact (shortComplexMap f)
    (shortExact A) (shortExact B) (quasiIso_sumMap f hf) (quasiIso_sumMap f hf)

end Total.NonpositiveTelescope


namespace Total.Map

/-- The single-column base case: totalizing the map of outer single complexes preserves a
    quasi-isomorphism, with the column at `p` corresponding to cochain shift `-p`. -/
theorem quasiIso_singleColumn
    {M N : CochainComplex C ℤ} (f : M ⟶ N) (p : ℤ) (hf : QuasiIso f)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj N) (up ℤ)] :
    QuasiIso (total.map
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f) (up ℤ)) := by
  letI := hf
  haveI : QuasiIso (total.map
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f) (up ℤ) ≫
        (ZeroColumn.Single.singleAtTotalIso N p).hom) := by
    rw [ZeroColumn.Single.singleAtTotalIso_hom_naturality]
    infer_instance
  exact quasiIso_of_comp_right _ (ZeroColumn.Single.singleAtTotalIso N p).hom

/-- The columnwise total comparison when the source and target are supported in the same
    single outer column. Only the quasi-isomorphism on that column is required. -/
theorem quasiIso_of_singleColumnSupport
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (f : A ⟶ B) (p : ℤ)
    (hA : ∀ i : ℤ, i ≠ p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i ≠ p → IsZero (B.X i)) (hf : QuasiIso (f.f p)) :
    QuasiIso (total.map f (up ℤ)) := by
  let eA := ZeroColumn.Single.singleSupportIso A p hA
  let eB := ZeroColumn.Single.singleSupportIso B p hB
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p)) (up ℤ) :=
    hasTotal_of_iso eA.symm (up ℤ)
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (B.X p)) (up ℤ) :=
    hasTotal_of_iso eB.symm (up ℤ)
  haveI := quasiIso_singleColumn (f.f p) p hf
  have he : total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map
      (f.f p)) (up ℤ) ≫ (total.mapIso eB (up ℤ)).hom =
      (total.mapIso eA (up ℤ)).hom ≫ total.map f (up ℤ) := by
    simp only [total.mapIso_hom, ← total.map_comp]
    exact congrArg (fun k => total.map k (up ℤ))
      (ZeroColumn.Single.singleSupportIso_hom_naturality f p hA hB)
  haveI : QuasiIso ((total.mapIso eA (up ℤ)).hom ≫ total.map f (up ℤ)) := by
    rw [← he]
    infer_instance
  exact quasiIso_of_comp_left (total.mapIso eA (up ℤ)).hom (total.map f (up ℤ))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite-column induction, with width `n` and arbitrary integer lower endpoint.
The induction removes the lowest column and applies the homological five lemma to the
canonical, degreewise split lowest-column sequences. -/
theorem quasiIso_of_columnInterval
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (p : ℤ) (n : ℕ)
    (hA : ∀ i : ℤ, i < p ∨ p + n < i → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p ∨ p + n < i → IsZero (B.X i))
    (f : A ⟶ B) (hf : ∀ i : ℤ, QuasiIso (f.f i)) :
    QuasiIso (total.map f (up ℤ)) := by
  induction n generalizing A B p with
  | zero =>
      exact quasiIso_of_singleColumnSupport f p
        (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hB i (by omega)) (hf p)
  | succ n ih =>
      let hA₀ : ∀ i : ℤ, i < p → IsZero (A.X i) := fun i hi ↦ hA i (Or.inl hi)
      let hB₀ : ∀ i : ℤ, i < p → IsZero (B.X i) := fun i hi ↦ hB i (Or.inl hi)
      have htA : ∀ i : ℤ, i < p + 1 ∨ (p + 1) + n < i →
          IsZero ((ColumnTruncation.obj A (p + 1)).X i) := by
        intro i hi
        exact ColumnTruncation.bounds A (p + 1) p (p + ((n + 1 : ℕ) : ℤ)) hA i (by
          push_cast at *
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega))
      have htB : ∀ i : ℤ, i < p + 1 ∨ (p + 1) + n < i →
          IsZero ((ColumnTruncation.obj B (p + 1)).X i) := by
        intro i hi
        exact ColumnTruncation.bounds B (p + 1) p (p + ((n + 1 : ℕ) : ℤ)) hB i (by
          push_cast at *
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega))
      letI := ColumnTruncation.hasTotal_of_bounds (ColumnTruncation.obj A (p + 1))
        (p + 1) ((p + 1) + n) htA
      letI := ColumnTruncation.hasTotal_of_bounds (ColumnTruncation.obj B (p + 1))
        (p + 1) ((p + 1) + n) htB
      letI : HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj
          (A.X p)) (up ℤ) :=
        ColumnTruncation.hasTotal_of_bounds _ p p fun i hi ↦
          isZero_single_obj_X (up ℤ) p (A.X p) i (by omega)
      letI : HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj
          (B.X p)) (up ℤ) :=
        ColumnTruncation.hasTotal_of_bounds _ p p fun i hi ↦
          isZero_single_obj_X (up ℤ) p (B.X p) i (by omega)
      letI : (ColumnTruncation.shortComplex A p hA₀).X₁.HasTotal (up ℤ) :=
        show (ColumnTruncation.obj A (p + 1)).HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₁.HasTotal (up ℤ) :=
        show (ColumnTruncation.obj B (p + 1)).HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex A p hA₀).X₂.HasTotal (up ℤ) :=
        show A.HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₂.HasTotal (up ℤ) :=
        show B.HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex A p hA₀).X₃.HasTotal (up ℤ) :=
        show HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p))
          (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₃.HasTotal (up ℤ) :=
        show HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (B.X p))
          (up ℤ) from inferInstance
      exact Total.ShortComplex.quasiIso_middle
        (ColumnTruncation.shortComplexMap f p hA₀ hB₀)
        (ColumnTruncation.splitting A p hA₀) (ColumnTruncation.splitting B p hB₀)
        (ih (p + 1) htA htB (ColumnTruncation.map f (p + 1))
          (ColumnTruncation.quasiIso_column f (p + 1) hf))
        (quasiIso_singleColumn (f.f p) p (hf p))

/-- The finite-column criterion, allowing an empty or reversed interval of bounds. -/
theorem quasiIso_of_columnBounds
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < a ∨ b < i → IsZero (B.X i))
    (f : A ⟶ B) (hf : ∀ i : ℤ, QuasiIso (f.f i)) :
    QuasiIso (total.map f (up ℤ)) :=
  quasiIso_of_columnInterval a (Int.toNat (b - a))
    (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hB i (by omega)) f hf

/-- A columnwise quasi-isomorphism between double complexes with finite antidiagonal support
induces a quasi-isomorphism on total complexes. -/
theorem quasiIso_of_columnwise
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]
    (hA : AntidiagonalSupport.Finite A) (hB : AntidiagonalSupport.Finite B)
    (f : A ⟶ B) (hf : ∀ p : ℤ, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (up ℤ)) := by
  classical
  rw [quasiIso_iff]
  intro n
  let s := (A.antidiagonalSupport (n - 1) ∪ A.antidiagonalSupport n ∪
      A.antidiagonalSupport (n + 1)) ∪
    (B.antidiagonalSupport (n - 1) ∪ B.antidiagonalSupport n ∪
      B.antidiagonalSupport (n + 1))
  have hs : s.Finite := (((hA (n - 1)).union (hA n)).union (hA (n + 1))).union
    (((hB (n - 1)).union (hB n)).union (hB (n + 1)))
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := hs.bddAbove
  have hzA (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1)
      (i : ℤ) (hi : i < a ∨ b < i) : IsZero ((A.X i).X (k - i)) := by
    by_contra hn
    have hm : i ∈ s := by
      rcases hk with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hn))
      · exact Or.inl (Or.inl (Or.inr hn))
      · exact Or.inl (Or.inr hn)
    have hia := ha hm
    have hib := hb hm
    omega
  have hzB (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1)
      (i : ℤ) (hi : i < a ∨ b < i) : IsZero ((B.X i).X (k - i)) := by
    by_contra hn
    have hm : i ∈ s := by
      rcases hk with rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl hn))
      · exact Or.inr (Or.inl (Or.inr hn))
      · exact Or.inr (Or.inr hn)
    have hia := ha hm
    have hib := hb hm
    omega
  letI := ColumnTruncation.hasTotal_of_finiteSupport (ColumnTruncation.obj A a)
    (ColumnTruncation.finiteSupport A a hA)
  letI := ColumnTruncation.hasTotal_of_finiteSupport (ColumnTruncation.obj B a)
    (ColumnTruncation.finiteSupport B a hB)
  letI := ColumnTruncation.hasTotal_of_bounds
    (ColumnTruncation.Prefix.obj (ColumnTruncation.obj A a) b) a b
    (ColumnTruncation.window_bounds A a b)
  letI := ColumnTruncation.hasTotal_of_bounds
    (ColumnTruncation.Prefix.obj (ColumnTruncation.obj B a) b) a b
    (ColumnTruncation.window_bounds B a b)
  let ft := ColumnTruncation.map f a
  let fw := ColumnTruncation.Prefix.map ft b
  letI := ColumnTruncation.ι_quasiIsoAt A a n
    (fun k hk i hi ↦ hzA k hk i (Or.inl hi))
  letI := ColumnTruncation.ι_quasiIsoAt B a n
    (fun k hk i hi ↦ hzB k hk i (Or.inl hi))
  have hztA (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1)
      (i : ℤ) (hi : b < i) :
      IsZero (((ColumnTruncation.obj A a).X i).X (k - i)) := by
    by_cases hia : a ≤ i
    · exact (hzA k hk i (Or.inr hi)).of_iso
        ((eval C (up ℤ) (k - i)).mapIso (ColumnTruncation.activeIso A a i hia))
    · exact (eval C (up ℤ) (k - i)).map_isZero
        (ColumnTruncation.isZero_X A a i (lt_of_not_ge hia))
  have hztB (k : ℤ) (hk : k = n - 1 ∨ k = n ∨ k = n + 1)
      (i : ℤ) (hi : b < i) :
      IsZero (((ColumnTruncation.obj B a).X i).X (k - i)) := by
    by_cases hia : a ≤ i
    · exact (hzB k hk i (Or.inr hi)).of_iso
        ((eval C (up ℤ) (k - i)).mapIso (ColumnTruncation.activeIso B a i hia))
    · exact (eval C (up ℤ) (k - i)).map_isZero
        (ColumnTruncation.isZero_X B a i (lt_of_not_ge hia))
  letI := ColumnTruncation.π_quasiIsoAt (ColumnTruncation.obj A a) b n hztA
  letI := ColumnTruncation.π_quasiIsoAt (ColumnTruncation.obj B a) b n hztB
  haveI : QuasiIso (total.map fw (up ℤ)) :=
    quasiIso_of_columnBounds a b (ColumnTruncation.window_bounds A a b)
      (ColumnTruncation.window_bounds B a b) fw
      (ColumnTruncation.Prefix.quasiIso_column ft b
        (ColumnTruncation.quasiIso_column f a hf))
  have hπ : total.map ft (up ℤ) ≫
      total.map (ColumnTruncation.Prefix.π (ColumnTruncation.obj B a) b) (up ℤ) =
      total.map (ColumnTruncation.Prefix.π (ColumnTruncation.obj A a) b) (up ℤ) ≫
        total.map fw (up ℤ) := by
    rw [← total.map_comp, ← total.map_comp, ColumnTruncation.Prefix.π_naturality]
  haveI : QuasiIsoAt (total.map ft (up ℤ) ≫
      total.map (ColumnTruncation.Prefix.π (ColumnTruncation.obj B a) b) (up ℤ)) n := by
    rw [hπ]
    infer_instance
  haveI : QuasiIsoAt (total.map ft (up ℤ)) n :=
    quasiIsoAt_of_comp_right (total.map ft (up ℤ))
      (total.map (ColumnTruncation.Prefix.π (ColumnTruncation.obj B a) b) (up ℤ)) n
  have hι : total.map (ColumnTruncation.ι A a) (up ℤ) ≫ total.map f (up ℤ) =
      total.map ft (up ℤ) ≫ total.map (ColumnTruncation.ι B a) (up ℤ) := by
    rw [← total.map_comp, ← total.map_comp, ColumnTruncation.ι_naturality]
  haveI : QuasiIsoAt (total.map (ColumnTruncation.ι A a) (up ℤ) ≫
      total.map f (up ℤ)) n := by
    rw [hι]
    infer_instance
  exact quasiIsoAt_of_comp_left (total.map (ColumnTruncation.ι A a) (up ℤ))
    (total.map f (up ℤ)) n

/-- A columnwise quasi-isomorphism between double complexes uniformly bounded above in both
directions induces a quasi-isomorphism on totals. Taking `a = 0` covers nonpositive columns.
The totals can be supplied by `Total.ColumnTruncation.hasTotal_of_upperBounds`. -/
theorem quasiIso_of_columnwise_boundedAbove
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (a b : ℤ)
    (hA₁ : ∀ p : ℤ, a < p → IsZero (A.X p))
    (hA₂ : ∀ p q : ℤ, b < q → IsZero ((A.X p).X q))
    (hB₁ : ∀ p : ℤ, a < p → IsZero (B.X p))
    (hB₂ : ∀ p q : ℤ, b < q → IsZero ((B.X p).X q))
    (f : A ⟶ B) (hf : ∀ p : ℤ, QuasiIso (f.f p)) :
    QuasiIso (total.map f (up ℤ)) :=
  quasiIso_of_columnwise (AntidiagonalSupport.Finite.of_upperBounds a b hA₁ hA₂)
    (AntidiagonalSupport.Finite.of_upperBounds a b hB₁ hB₂) f hf

set_option backward.isDefEq.respectTransparency false in
/-- The canonical signed symmetry of total complexes commutes with totalized maps. -/
@[reassoc]
theorem totalFlipIso_hom_naturality
    {C : Type u} [Category.{v} C] [Preadditive C]
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (f : A ⟶ B) :
    total.map (K := A.flip) (L := B.flip)
        ((flipFunctor C (up ℤ) (up ℤ)).map f) (up ℤ) ≫
        (B.totalFlipIso (up ℤ)).hom =
      (A.totalFlipIso (up ℤ)).hom ≫ total.map f (up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply total.hom_ext
  intro p q h
  simp only [comp_f, Category.assoc, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom,
    ιTotal_totalFlipIso_f_hom_assoc,
    Linear.units_smul_comp, Linear.comp_units_smul, ιTotal_map, flipFunctor_map_f_f]

/-- A rowwise quasi-isomorphism between double complexes with finite antidiagonal support induces
a quasi-isomorphism on total complexes. -/
theorem quasiIso_of_rowwise
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]
    (hA : AntidiagonalSupport.Finite A) (hB : AntidiagonalSupport.Finite B)
    (f : A ⟶ B)
    (hf : ∀ q : ℤ,
      QuasiIso (((HomologicalComplex₂.flipFunctor C (up ℤ) (up ℤ)).map f).f q)) :
    QuasiIso (HomologicalComplex₂.total.map f (up ℤ)) := by
  haveI := quasiIso_of_columnwise (A := A.flip) (B := B.flip) hA.flip hB.flip
    ((flipFunctor C (up ℤ) (up ℤ)).map f) hf
  haveI : QuasiIso ((A.totalFlipIso (up ℤ)).hom ≫ total.map f (up ℤ)) := by
    rw [← totalFlipIso_hom_naturality]
    infer_instance
  exact quasiIso_of_comp_left (A.totalFlipIso (up ℤ)).hom (total.map f (up ℤ))

/-- A uniform lower bound in the inner direction makes every brutal outer tail
have finite antidiagonals. The outer direction itself can be unbounded. -/
theorem finiteSupport_tail_of_innerLowerBound
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a b : ℤ)
    (hA : ∀ p q : ℤ, q < b → IsZero ((A.X p).X q)) :
    AntidiagonalSupport.Finite (ColumnTruncation.obj A a) := by
  intro n
  apply (Set.finite_Icc a (n - b)).subset
  intro p hp
  constructor
  · by_contra! h
    exact hp ((eval C (up ℤ) (n - p)).map_isZero
      (ColumnTruncation.isZero_X A a p h))
  · by_contra! h
    have hpa : a ≤ p := by
      by_contra! hh
      exact hp ((eval C (up ℤ) (n - p)).map_isZero
        (ColumnTruncation.isZero_X A a p hh))
    exact hp ((hA p (n - p) (by omega)).of_iso
      ((eval C (up ℤ) (n - p)).mapIso (ColumnTruncation.activeIso A a p hpa)))

local instance hasTotal_of_countableCoproducts [HasCountableCoproducts C]
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : A.HasTotal (up ℤ) :=
  fun _ ↦ inferInstance

/-- Columnwise comparison with a uniform inner lower bound, allowing arbitrary
outer support. Brutal tails give the bounded comparisons, and the natural,
degreewise split telescope assembles them using exact countable coproducts. -/
theorem quasiIso_of_columnwise_innerBoundedBelow
    [HasCountableCoproducts C] [CountableAB4 C]
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (b : ℤ)
    (hA : ∀ p q : ℤ, q < b → IsZero ((A.X p).X q))
    (hB : ∀ p q : ℤ, q < b → IsZero ((B.X p).X q))
    (f : A ⟶ B) (hf : ∀ p : ℤ, QuasiIso (f.f p)) :
    QuasiIso (total.map f (up ℤ)) := by
  apply Total.NonpositiveTelescope.quasiIso_of_windows f
  intro N
  exact quasiIso_of_columnwise
    (finiteSupport_tail_of_innerLowerBound A (-(N : ℤ)) b hA)
    (finiteSupport_tail_of_innerLowerBound B (-(N : ℤ)) b hB)
    (ColumnTruncation.map f (-(N : ℤ)))
    (ColumnTruncation.quasiIso_column f (-(N : ℤ)) hf)

/-- Rowwise comparison for a double complex bounded below in the outer direction
and unbounded vertically. The bounded stages are the vertical stupid truncations;
the signed symmetry identifies the resulting comparison with `total.map f`. -/
theorem quasiIso_of_rowwise_outerBoundedBelow
    [HasCountableCoproducts C] [CountableAB4 C]
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (a : ℤ)
    (hA : ∀ p q : ℤ, p < a → IsZero ((A.X p).X q))
    (hB : ∀ p q : ℤ, p < a → IsZero ((B.X p).X q))
    (f : A ⟶ B)
    (hf : ∀ q : ℤ,
      QuasiIso (((flipFunctor C (up ℤ) (up ℤ)).map f).f q)) :
    QuasiIso (total.map f (up ℤ)) := by
  haveI := quasiIso_of_columnwise_innerBoundedBelow (A := A.flip) (B := B.flip) a
    (fun p q hq ↦ hA q p hq) (fun p q hq ↦ hB q p hq)
    ((flipFunctor C (up ℤ) (up ℤ)).map f) hf
  haveI : QuasiIso ((A.totalFlipIso (up ℤ)).hom ≫ total.map f (up ℤ)) := by
    rw [← totalFlipIso_hom_naturality]
    infer_instance
  exact quasiIso_of_comp_left (A.totalFlipIso (up ℤ)).hom (total.map f (up ℤ))

end Total.Map

namespace Total.Map

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The column augmentation criterion follows by applying the rowwise total comparison
to the actual map from the single column. -/
theorem quasiIso_from_zeroColumn
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (hfin : AntidiagonalSupport.Finite A)
    (hexact : ∀ q p : ℤ, p ≠ 0 → (A.flip.X q).ExactAt p)
    (f : K ⟶ A.zeroColumn) (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0)
    (hfHomology : ∀ q : ℤ, IsIso (ZeroColumn.Homology.map f hf q)) :
    QuasiIso (ZeroColumn.ToTotal.map f hf) := by
  let S := (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj K
  let a : S ⟶ A := HomologicalComplex.mkHomFromSingle f (fun k hk ↦ by
    obtain rfl : k = 1 := hk.symm
    exact (ZeroColumn.comp_d_eq_zero_iff f).2 hf)
  letI : HomologicalComplex₂.HasTotal S (up ℤ) := Total.ColumnTruncation.hasTotal_of_bounds S 0 0
    (fun i hi ↦ isZero_single_obj_X (up ℤ) 0 K i (by omega))
  have hS : AntidiagonalSupport.Finite S := by
    intro n
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro p hp
    by_contra h
    exact hp ((eval C (up ℤ) (n - p)).map_isZero
      (isZero_single_obj_X (up ℤ) 0 K p (by simpa using h)))
  have hrow : ∀ q : ℤ, QuasiIso (((flipFunctor C (up ℤ) (up ℤ)).map a).f q) := by
    intro q
    let E := eval C (up ℤ) q
    let e := (HomologicalComplex.singleMapHomologicalComplex E (up ℤ) 0).app K
    let b := e.inv ≫ ((flipFunctor C (up ℤ) (up ℤ)).map a).f q
    have hb0 : b.f 0 = (singleObjXSelf (up ℤ) 0 (K.X q)).hom ≫ f.f q := by
      change ((HomologicalComplex.singleMapHomologicalComplex E (up ℤ) 0).inv.app K).f 0 ≫
        (a.f 0).f q = _
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
      change (_ ≫ E.map (singleObjXSelf (up ℤ) 0 K).inv) ≫ (a.f 0).f q = _
      dsimp only [a]
      rw [HomologicalComplex.mkHomFromSingle_f]
      change (_ ≫ (singleObjXSelf (up ℤ) 0 K).inv.f q) ≫
        ((singleObjXSelf (up ℤ) 0 K).hom.f q ≫ f.f q) = _
      simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]
      rfl
    have hc : (singleObjCyclesSelfIso (up ℤ) 0 (K.X q)).inv ≫ cyclesMap b 0 =
        ZeroColumn.Cycles.map f hf q := by
      apply (cancel_mono ((A.flip.X q).iCycles 0)).mp
      erw [Category.assoc, cyclesMap_i, ← Category.assoc,
        singleObjCyclesSelfIso_inv_iCycles, hb0]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (ZeroColumn.Cycles.mapOf_iCycles f (ZeroColumn.Cycles.flip_cycles f hf) q).symm
    have hh : (singleObjHomologySelfIso (up ℤ) 0 (K.X q)).inv ≫ homologyMap b 0 =
        ZeroColumn.Homology.map f hf q := by
      rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
        homologyπ_naturality, ← Category.assoc, hc]
      rfl
    have hb : QuasiIso b := by
      rw [quasiIso_iff]
      intro n
      by_cases hn : n = 0
      · subst n
        rw [quasiIsoAt_iff_isIso_homologyMap]
        haveI : IsIso ((singleObjHomologySelfIso (up ℤ) 0 (K.X q)).inv ≫ homologyMap b 0) :=
          hh.symm ▸ hfHomology q
        exact IsIso.of_isIso_comp_left (singleObjHomologySelfIso (up ℤ) 0 (K.X q)).inv _
      · rw [quasiIsoAt_iff_exactAt b n (exactAt_single_obj (up ℤ) 0 (K.X q) n hn)]
        exact hexact q n hn
    letI := hb
    exact quasiIso_of_comp_left e.inv _
  letI := quasiIso_of_rowwise hS hfin a hrow
  have hfac : (ZeroColumn.Single.singleZeroTotalIso (M := K)).hom ≫ total.map a (up ℤ) =
      ZeroColumn.ToTotal.map f hf := by
    rw [ZeroColumn.Single.singleZeroTotalIso_hom, ← ZeroColumn.Single.toTotal_comp]
    ext q
    simp only [Category.id_comp, ZeroColumn.Single.toTotal_f,
      ZeroColumn.Single.toColumn, HomologicalComplex.comp_f]
    dsimp only [a]
    rw [HomologicalComplex.mkHomFromSingle_f]
    simp only [← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
    rfl
  rw [← hfac]
  infer_instance

end Total.Map

namespace ZeroRow

namespace ToTotal

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If transverse homology is concentrated on the zeroth row and the prescribed row map
identifies degree-zero vertical homology, then the row-to-total map is a quasi-isomorphism. -/
theorem quasiIso_of_exact
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (hfin : AntidiagonalSupport.Finite A)
    (hexact : ∀ p q : ℤ, q ≠ 0 → (A.X p).ExactAt q)
    (f : K ⟶ A.zeroRow) (hf : ∀ p : ℤ, f.f p ≫ (A.X p).d 0 1 = 0)
    (hfHomology : ∀ p : ℤ, IsIso (ZeroRow.Homology.map f hf p)) :
    QuasiIso (ZeroRow.ToTotal.map f hf) := by
  letI := Total.Map.quasiIso_from_zeroColumn (A := A.flip) hfin.flip hexact f hf hfHomology
  have hfac : ZeroColumn.ToTotal.map (A := A.flip) f hf ≫ (A.totalFlipIso (up ℤ)).hom =
      ZeroRow.ToTotal.map f hf := by
    ext n
    change (f.f n ≫ A.flip.ιTotal (up ℤ) 0 n n _) ≫
      (A.totalFlipIso (up ℤ)).hom.f n = f.f n ≫ A.ιTotal (up ℤ) n 0 n _
    erw [Category.assoc, ιTotal_totalFlipIso_f_hom]
    change f.f n ≫ ((n * (0 : ℤ)).negOnePow • _) = _
    simp only [mul_zero, Int.negOnePow_zero, one_smul]
  rw [← hfac]
  infer_instance

/-- Lemma 12.25.4: vanishing below the zeroth row and exactness above it reduce the transverse
homology condition to the cycle-map condition. -/
@[stacks 0133 "quasi-isomorphism from the zeroth row to the total complex"]
theorem quasiIso_of_vanish_below
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (hfin : AntidiagonalSupport.Finite A)
    (hvanish : ∀ p q : ℤ, q < 0 → IsZero ((A.X p).X q))
    (hexact : ∀ p q : ℤ, 0 < q → (A.X p).ExactAt q)
    (f : K ⟶ A.zeroRow) (hf : ∀ p : ℤ, f.f p ≫ (A.X p).d 0 1 = 0)
    (hfCycles : ∀ p : ℤ, IsIso (ZeroRow.Cycles.map f hf p)) :
    QuasiIso (ZeroRow.ToTotal.map f hf) := by
  refine quasiIso_of_exact hfin ?_ f hf ?_
  · intro p q hq
    rcases lt_or_gt_of_ne hq with hq | hq
    · rw [HomologicalComplex.exactAt_iff]
      exact CategoryTheory.ShortComplex.exact_of_isZero_X₂ _ (hvanish p q hq)
    · exact hexact p q hq
  · intro p
    letI := hfCycles p
    haveI : IsIso ((A.X p).homologyπ 0) :=
      (A.X p).isIso_homologyπ (-1) 0 (by simp)
        ((hvanish p (-1) (by omega)).eq_of_src _ _)
    dsimp only [ZeroRow.Homology.map]
    infer_instance

end ToTotal

end ZeroRow

namespace ZeroColumn

namespace ToTotal

/-- If transverse homology is concentrated on the zeroth column and the prescribed column map
identifies degree-zero horizontal homology, then the column-to-total map is a quasi-isomorphism. -/
theorem quasiIso_of_exact
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (hfin : AntidiagonalSupport.Finite A)
    (hexact : ∀ q p : ℤ, p ≠ 0 → (A.flip.X q).ExactAt p)
    (f : K ⟶ A.zeroColumn) (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0)
    (hfHomology : ∀ q : ℤ, IsIso (ZeroColumn.Homology.map f hf q)) :
    QuasiIso (ZeroColumn.ToTotal.map f hf) :=
  Total.Map.quasiIso_from_zeroColumn hfin hexact f hf hfHomology

/-- Lemma 12.25.4 in the exchanged orientation: vanishing left of the zeroth column and
exactness to its right reduce the transverse homology condition to the cycle-map condition. -/
@[stacks 0133 "quasi-isomorphism from the zeroth column to the total complex"]
theorem quasiIso_of_vanish_left
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (hfin : AntidiagonalSupport.Finite A)
    (hvanish : ∀ p q : ℤ, p < 0 → IsZero ((A.X p).X q))
    (hexact : ∀ q p : ℤ, 0 < p → (A.flip.X q).ExactAt p)
    (f : K ⟶ A.zeroColumn) (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0)
    (hfCycles : ∀ q : ℤ, IsIso (ZeroColumn.Cycles.map f hf q)) :
    QuasiIso (ZeroColumn.ToTotal.map f hf) := by
  refine quasiIso_of_exact hfin ?_ f hf ?_
  · intro q p hp
    rcases lt_or_gt_of_ne hp with hp | hp
    · rw [HomologicalComplex.exactAt_iff]
      exact CategoryTheory.ShortComplex.exact_of_isZero_X₂ _ (hvanish p q hp)
    · exact hexact q p hp
  · intro q
    letI := hfCycles q
    haveI : IsIso ((A.flip.X q).homologyπ 0) :=
      (A.flip.X q).isIso_homologyπ (-1) 0 (by simp)
        ((hvanish (-1) q (by omega)).eq_of_src _ _)
    change IsIso (ZeroColumn.Cycles.map f hf q ≫ (A.flip.X q).homologyπ 0)
    infer_instance

end ToTotal

end ZeroColumn

namespace Total.ExtendNat

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The usual cohomological signs on nonnegative bidegrees. -/
abbrev tensorSigns : (up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_succ, mul_neg, mul_one]

local instance : (up ℕ).TensorSigns := tensorSigns

/-- Extend a nonnegative double complex by zero in both directions. -/
abbrev bicomplex (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  (((embeddingUpNat.extendFunctor C).mapHomologicalComplex (up ℕ)).obj A).extend
    embeddingUpNat

/-- At a retained outer degree the column is the extension of the original column. -/
def columnIso (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) (p : ℕ) :
    (bicomplex A).X (p : ℤ) ≅ (A.X p).extend embeddingUpNat :=
  HomologicalComplex.extendXIso _ embeddingUpNat rfl

/-- The bidegree identification of extension by zero with the original double complex. -/
def bidegreeIso (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) (p q : ℕ) :
    ((bicomplex A).X (p : ℤ)).X (q : ℤ) ≅ (A.X p).X q :=
  (eval C (up ℤ) (q : ℤ)).mapIso (columnIso A p) ≪≫
    (A.X p).extendXIso embeddingUpNat rfl

/-- Extension has no negative outer degrees. -/
theorem isZero_outer (A : HomologicalComplex₂ C (up ℕ) (up ℕ))
    (p : ℤ) (hp : p < 0) : IsZero ((bicomplex A).X p) :=
  CochainComplex.isZero_of_isStrictlyGE _ 0 p hp

/-- Extension has no negative inner degrees. -/
theorem isZero_inner (A : HomologicalComplex₂ C (up ℕ) (up ℕ))
    (p q : ℤ) (hq : q < 0) : IsZero (((bicomplex A).X p).X q) := by
  cases p with
  | ofNat p =>
    exact (CochainComplex.isZero_of_isStrictlyGE _ 0 q hq).of_iso
      ((eval C (up ℤ) q).mapIso (columnIso A p))
  | negSucc p =>
    exact (eval C (up ℤ) q).map_isZero (isZero_outer A _ (by omega))

/-- The extended double complex has finite antidiagonals: the support in degree n
is contained in the integer interval [0,n]. -/
theorem finiteSupport (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) :
    AntidiagonalSupport.Finite (bicomplex A) := by
  intro n
  apply (Set.finite_Icc 0 n).subset
  intro p hp
  constructor
  · by_contra! h
    exact hp ((eval C (up ℤ) (n - p)).map_isZero (isZero_outer A p h))
  · by_contra! h
    exact hp (isZero_inner A p (n - p) (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- The retained horizontal differential, in the original bidegrees. -/
@[reassoc]
theorem d_outer (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) (p p' q : ℕ) :
    (bidegreeIso A p q).inv ≫ ((bicomplex A).d (p : ℤ) (p' : ℤ)).f (q : ℤ) ≫
      (bidegreeIso A p' q).hom = (A.d p p').f q := by
  erw [HomologicalComplex.extend_d_eq (K := (((embeddingUpNat.extendFunctor C).mapHomologicalComplex (up ℕ)).obj A)) (e := embeddingUpNat) (i := p) (j := p') rfl rfl]
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_d,
    ComplexShape.Embedding.extendFunctor_map]
  erw [HomologicalComplex.extendMap_f _ embeddingUpNat (i := q) rfl]
  simp [bidegreeIso, columnIso, Category.assoc, ← HomologicalComplex.comp_f_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The retained vertical differential, in the original bidegrees. -/
@[reassoc]
theorem d_inner (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) (p q q' : ℕ) :
    (bidegreeIso A p q).inv ≫ ((bicomplex A).X (p : ℤ)).d (q : ℤ) (q' : ℤ) ≫
      (bidegreeIso A p q').hom = (A.X p).d q q' := by
  simp only [bidegreeIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, eval_map, Category.assoc]
  rw [HomologicalComplex.Hom.comm_assoc]
  simp only [← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    Category.id_comp]
  erw [HomologicalComplex.extend_d_eq (K := A.X p) (e := embeddingUpNat)
    (i := q) (j := q') rfl rfl]
  simp [Category.assoc]

variable (A : HomologicalComplex₂ C (up ℕ) (up ℕ))
variable [A.HasTotal (up ℕ)] [(bicomplex A).HasTotal (up ℤ)]

/-- Retain the nonnegative summands on an integer antidiagonal. -/
def summand : ∀ p q n : ℤ, (p + q = n) →
    (((bicomplex A).X p).X q ⟶ ((A.total (up ℕ)).extend embeddingUpNat).X n)
  | .ofNat p, .ofNat q, .ofNat n, h =>
    (bidegreeIso A p q).hom ≫ A.ιTotal (up ℕ) p q n (by
      change p + q = n
      change (p : ℤ) + (q : ℤ) = (n : ℤ) at h
      omega) ≫
      ((A.total (up ℕ)).extendXIso embeddingUpNat (i := n) rfl).inv
  | .negSucc _, _, _, _ => 0
  | .ofNat _, .negSucc _, _, _ => 0
  | .ofNat _, .ofNat _, .negSucc _, _ => 0

/-- The degreewise comparison from the integer total to the extended natural total. -/
def component (n : ℤ) : ((bicomplex A).total (up ℤ)).X n ⟶
    ((A.total (up ℕ)).extend embeddingUpNat).X n :=
  (bicomplex A).totalDesc (fun p q h ↦ summand A p q n h)

@[reassoc]
theorem ι_component (p q n : ℤ) (h : p + q = n) :
    (bicomplex A).ιTotal (up ℤ) p q n h ≫ component A n = summand A p q n h :=
  ι_totalDesc _ _ _ _ h

/-- The inverse degreewise map, retaining precisely the original summands. -/
def inverseComponent : ∀ n : ℤ, ((A.total (up ℕ)).extend embeddingUpNat).X n ⟶
    ((bicomplex A).total (up ℤ)).X n
  | .ofNat n =>
    ((A.total (up ℕ)).extendXIso embeddingUpNat (i := n) rfl).hom ≫
      A.totalDesc (fun p q h ↦ (bidegreeIso A p q).inv ≫
        (bicomplex A).ιTotal (up ℤ) (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = (n : ℤ); change p + q = n at h; omega))
  | .negSucc _ => 0

set_option backward.isDefEq.respectTransparency false in
/-- The explicit components are inverse on the integer total. -/
theorem component_inverseComponent (n : ℤ) :
    component A n ≫ inverseComponent A n = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  cases p with
  | negSucc p =>
    exact ((eval C (up ℤ) q).map_isZero (isZero_outer A _ (by omega))).eq_of_src _ _
  | ofNat p =>
    cases q with
    | negSucc q => exact (isZero_inner A _ _ (by omega)).eq_of_src _ _
    | ofNat q =>
      obtain rfl : n = ((p + q : ℕ) : ℤ) := by simpa using h.symm
      rw [← Category.assoc, ι_component]
      simp [summand, inverseComponent, Category.assoc, ι_totalDesc]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit components are inverse on the extended nonnegative total. -/
theorem inverseComponent_component (n : ℤ) :
    inverseComponent A n ≫ component A n = 𝟙 _ := by
  cases n with
  | negSucc n =>
    exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by omega)).eq_of_src _ _
  | ofNat n =>
    apply (cancel_epi ((A.total (up ℕ)).extendXIso embeddingUpNat (i := n) rfl).inv).mp
    simp only [inverseComponent, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply total.hom_ext
    intro p q h
    rw [ι_totalDesc_assoc, Category.assoc]
    erw [ι_component A (p : ℤ) (q : ℤ) (n : ℤ)]
    simp [summand, Category.assoc]

/-- The degreewise total-extension isomorphism, with explicit inverse. -/
def totalXIso (n : ℤ) : ((bicomplex A).total (up ℤ)).X n ≅
    ((A.total (up ℕ)).extend embeddingUpNat).X n where
  hom := component A n
  inv := inverseComponent A n
  hom_inv_id := component_inverseComponent A n
  inv_hom_id := inverseComponent_component A n

/-- Extension by zero preserves the cohomological signs. -/
theorem sign_nat (p : ℕ) : (p : ℤ).negOnePow = (-1 : ℤˣ) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, ih, pow_succ, mul_neg, mul_one]

/-- The total-extension comparison commutes with differentials. -/
theorem component_comm (n n' : ℤ) (h : (up ℤ).Rel n n') :
    component A n ≫ ((A.total (up ℕ)).extend embeddingUpNat).d n n' =
      ((bicomplex A).total (up ℤ)).d n n' ≫ component A n' := by
  obtain rfl : n' = n + 1 := h.symm
  apply total.hom_ext
  intro p q hpq
  cases p with
  | negSucc p =>
    exact ((eval C (up ℤ) q).map_isZero (isZero_outer A _ (by omega))).eq_of_src _ _
  | ofNat p =>
    cases q with
    | negSucc q => exact (isZero_inner A _ _ (by omega)).eq_of_src _ _
    | ofNat q =>
      obtain rfl : n = ((p + q : ℕ) : ℤ) := by simpa using hpq.symm
      rw [← Category.assoc, ι_component]
      change summand A (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) _ ≫
          ((A.total (up ℕ)).extend embeddingUpNat).d
            ((p + q : ℕ) : ℤ) ((p + q + 1 : ℕ) : ℤ) =
        (bicomplex A).ιTotal (up ℤ) (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) _ ≫
          (((bicomplex A).total (up ℤ)).d
            ((p + q : ℕ) : ℤ) ((p + q + 1 : ℕ) : ℤ) ≫
          component A ((p + q + 1 : ℕ) : ℤ))
      erw [HomologicalComplex.extend_d_eq (K := A.total (up ℕ)) (e := embeddingUpNat)
        (i := p + q) (j := p + q + 1) rfl rfl]
      simp only [summand, Category.assoc, Iso.inv_hom_id_assoc]
      rw [HomologicalComplex₂.total_d (bicomplex A), Preadditive.add_comp,
        Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
        (bicomplex A).d₁_eq (up ℤ)
          (show (up ℤ).Rel (p : ℤ) ((p + 1 : ℕ) : ℤ) by simp) (q : ℤ)
          ((p + q + 1 : ℕ) : ℤ) (by change _ + _ = _; omega),
        (bicomplex A).d₂_eq (up ℤ) (p : ℤ)
          (show (up ℤ).Rel (q : ℤ) ((q + 1 : ℕ) : ℤ) by simp)
          ((p + q + 1 : ℕ) : ℤ) (by change _ + _ = _; omega)]
      simp only [show ε₁ (up ℤ) (up ℤ) (up ℤ) ((p : ℤ), (q : ℤ)) = 1 from rfl,
        show ε₂ (up ℤ) (up ℤ) (up ℤ) ((p : ℤ), (q : ℤ)) = (p : ℤ).negOnePow from rfl,
        one_smul, Linear.units_smul_comp, Category.assoc, ι_component]
      apply (cancel_epi (bidegreeIso A p q).inv).mp
      simp only [summand, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp,
        Linear.comp_units_smul, d_outer_assoc, d_inner_assoc, sign_nat]
      rw [HomologicalComplex₂.total_d A, Preadditive.add_comp,
        Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
        A.d₁_eq (up ℕ) (show (up ℕ).Rel p (p + 1) from rfl) q (p + q + 1)
          (by change p + 1 + q = p + q + 1; omega),
        A.d₂_eq (up ℕ) p (show (up ℕ).Rel q (q + 1) from rfl) (p + q + 1)
          (by change p + (q + 1) = p + q + 1; omega)]
      simp only [show ε₁ (up ℕ) (up ℕ) (up ℕ) (p, q) = 1 from rfl,
        show ε₂ (up ℕ) (up ℕ) (up ℕ) (p, q) = (-1 : ℤˣ) ^ p from rfl,
        one_smul, Linear.units_smul_comp, Category.assoc]
      simp only [Preadditive.comp_add, Linear.comp_units_smul,
        d_outer_assoc, d_inner_assoc]

/-- Totalization of the extended double complex equals extension of its total.
The inverse is the explicit coproduct map defined above. -/
def totalIso : (bicomplex A).total (up ℤ) ≅ (A.total (up ℕ)).extend embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (totalXIso A) (component_comm A)

@[reassoc]
theorem ι_totalIso_hom (p q n : ℕ) (h : p + q = n) :
    (bicomplex A).ιTotal (up ℤ) (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = (n : ℤ); change p + q = n at h; omega) ≫
        (totalIso A).hom.f (n : ℤ) =
      (bidegreeIso A p q).hom ≫ A.ιTotal (up ℕ) p q n h ≫
        ((A.total (up ℕ)).extendXIso embeddingUpNat (i := n) rfl).inv :=
  ι_component A _ _ _ _

/-- The zeroth row of a nonnegative double complex. -/
abbrev row (A : HomologicalComplex₂ C (up ℕ) (up ℕ)) : CochainComplex C ℕ :=
  ((eval C (up ℕ) 0).mapHomologicalComplex (up ℕ)).obj A

variable {A}
variable {K : CochainComplex C ℕ}

/-- Extend a prescribed map to the zeroth row, using its actual components. -/
def rowMap (f : K ⟶ row A) : K.extend embeddingUpNat ⟶ (bicomplex A).zeroRow where
  f n := match n with
    | .ofNat p => (K.extendXIso embeddingUpNat (i := p) rfl).hom ≫
        f.f p ≫ (bidegreeIso A p 0).inv
    | .negSucc _ => 0
  comm' n n' h := by
    obtain rfl : n' = n + 1 := h.symm
    cases n with
    | negSucc n =>
      exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by omega)).eq_of_src _ _
    | ofNat n =>
      change ((K.extendXIso embeddingUpNat (i := n) rfl).hom ≫
          f.f n ≫ (bidegreeIso A n 0).inv) ≫
          ((bicomplex A).d (n : ℤ) ((n + 1 : ℕ) : ℤ)).f 0 =
        (K.extend embeddingUpNat).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
          (K.extendXIso embeddingUpNat (i := n + 1) rfl).hom ≫
            f.f (n + 1) ≫ (bidegreeIso A (n + 1) 0).inv
      apply (cancel_epi (K.extendXIso embeddingUpNat (i := n) rfl).inv).mp
      apply (cancel_mono (bidegreeIso A (n + 1) 0).hom).mp
      erw [K.extend_d_eq embeddingUpNat (i := n) (j := n + 1) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id]
      erw [d_outer A n (n + 1) 0]
      exact f.comm n (n + 1)

/-- The row extension preserves the prescribed vertical cycle condition. -/
theorem rowMap_cycles (f : K ⟶ row A)
    (hf : ∀ p : ℕ, f.f p ≫ (A.X p).d 0 1 = 0) :
    ∀ p : ℤ, (rowMap f).f p ≫ ((bicomplex A).X p).d 0 1 = 0 := by
  intro p
  cases p with
  | negSucc p => simp [rowMap]
  | ofNat p =>
    apply (cancel_epi (K.extendXIso embeddingUpNat (i := p) rfl).inv).mp
    apply (cancel_mono (bidegreeIso A p 1).hom).mp
    simp only [rowMap, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp,
      comp_zero, zero_comp]
    erw [d_inner A p 0 1]
    exact hf p

/-- The actual cycle map to a nonnegative column. -/
def rowCyclesMap (f : K ⟶ row A)
    (hf : ∀ p : ℕ, f.f p ≫ (A.X p).d 0 1 = 0) (p : ℕ) :
    K.X p ⟶ (A.X p).cycles 0 :=
  (A.X p).liftCycles (f.f p) 1 (by simp) (hf p)

/-- Cycle identification for a retained column, including its degree-zero boundary. -/
def columnCyclesIso (p : ℕ) :
    ((bicomplex A).X (p : ℤ)).cycles 0 ≅ (A.X p).cycles 0 :=
  (cyclesFunctor C (up ℤ) 0).mapIso (columnIso A p) ≪≫
    (A.X p).extendCyclesIso embeddingUpNat (j := 0) rfl

/-- The zeroth-row cycle map after extension is the original cycle map,
under the specified source and cycle identifications. -/
theorem rowMap_cyclesMap (f : K ⟶ row A)
    (hf : ∀ p : ℕ, f.f p ≫ (A.X p).d 0 1 = 0) (p : ℕ) :
    ZeroRow.Cycles.map (rowMap f) (rowMap_cycles f hf) (p : ℤ) ≫
        (columnCyclesIso (A := A) p).hom =
      (K.extendXIso embeddingUpNat (i := p) rfl).hom ≫ rowCyclesMap f hf p := by
  apply (cancel_mono ((A.X p).iCycles 0)).mp
  simp only [columnCyclesIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, extendCyclesIso_hom_iCycles, cyclesFunctor_map,
    cyclesMap_i_assoc, ZeroRow.Cycles.map_iCycles_assoc, rowMap,
    rowCyclesMap, liftCycles_i]
  simp [bidegreeIso, Category.assoc, ← HomologicalComplex.comp_f_assoc,
    ← HomologicalComplex.comp_f]

/-- The nonnegative zeroth-row criterion applies to the actual prescribed
axis-to-total components. Its proof uses the integer zeroth-row criterion and
the explicit total-extension comparison. -/
theorem quasiIso_of_zeroRow (f : K ⟶ row A)
    (hf : ∀ p : ℕ, f.f p ≫ (A.X p).d 0 1 = 0)
    (hexact : ∀ p q : ℕ, 0 < q → (A.X p).ExactAt q)
    (hcycles : ∀ p : ℕ, IsIso (rowCyclesMap f hf p))
    (g : K ⟶ A.total (up ℕ))
    (hg : ∀ n : ℕ, g.f n = f.f n ≫ A.ιTotal (up ℕ) n 0 n (Nat.add_zero n)) :
    QuasiIso g := by
  have hpos : ∀ p q : ℤ, 0 < q → ((bicomplex A).X p).ExactAt q := by
    intro p q hq
    cases p with
    | negSucc p =>
      rw [HomologicalComplex.exactAt_iff]
      exact CategoryTheory.ShortComplex.exact_of_isZero_X₂ _
        ((eval C (up ℤ) q).map_isZero (isZero_outer A _ (by omega)))
    | ofNat p =>
      cases q with
      | negSucc q => omega
      | ofNat q =>
        exact ((HomologicalComplex.extend_exactAt_iff (A.X p) embeddingUpNat
          (j := q) rfl).2 (hexact p q (by
            change (0 : ℤ) < (q : ℤ) at hq
            exact_mod_cast hq))).of_iso (columnIso A p).symm
  have hc : ∀ p : ℤ,
      IsIso (ZeroRow.Cycles.map (rowMap f) (rowMap_cycles f hf) p) := by
    intro p
    cases p with
    | negSucc p =>
      have hz := isZero_outer A (Int.negSucc p) (by omega)
      have hz' : IsZero (((bicomplex A).X (Int.negSucc p)).cycles 0) :=
        (cyclesFunctor C (up ℤ) 0).map_isZero hz
      exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by omega)).isIso hz' _
    | ofNat p =>
      letI := hcycles p
      haveI : IsIso (ZeroRow.Cycles.map (rowMap f) (rowMap_cycles f hf) (p : ℤ) ≫
          (columnCyclesIso (A := A) p).hom) := by
        rw [rowMap_cyclesMap f hf p]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (columnCyclesIso (A := A) p).hom
  let a := ZeroRow.ToTotal.map (rowMap f) (rowMap_cycles f hf)
  haveI : QuasiIso a := ZeroRow.ToTotal.quasiIso_of_vanish_below (finiteSupport A)
    (isZero_inner A) hpos (rowMap f) (rowMap_cycles f hf) hc
  have hfac : a ≫ (totalIso A).hom = HomologicalComplex.extendMap g embeddingUpNat := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | negSucc n =>
      exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by omega)).eq_of_src _ _
    | ofNat n =>
      simp only [a, HomologicalComplex.comp_f, ZeroRow.ToTotal.map_f,
        rowMap, Category.assoc]
      erw [ι_totalIso_hom A n 0 n (Nat.add_zero n),
        extendMap_f g embeddingUpNat (i := n) rfl]
      rw [hg n]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]

  apply (HomologicalComplex.quasiIso_extendMap_iff g embeddingUpNat).mp
  rw [← hfac]
  infer_instance

end Total.ExtendNat

end HomologicalComplex₂
