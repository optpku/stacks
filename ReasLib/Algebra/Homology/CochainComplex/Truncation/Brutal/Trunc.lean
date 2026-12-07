module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal

/-!
# The brutal tower in the `stupidTrunc` model

This leaf constructs integer-cutoff brutal stages, inclusions and comparisons directly in
mathlib's `HomologicalComplex.stupidTrunc` model. The negative-cutoff sequential tower
specializes this owner and retains its comparison with the stupid-filtration model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Cutoff

/-- Brutal lower truncation at an arbitrary integer cutoff. -/
noncomputable abbrev obj (K : CochainComplex A ℤ) (p : ℤ) : CochainComplex A ℤ :=
  K.stupidTrunc (embeddingUpIntGE p)

/-- The inclusion is the canonical term identification in retained degrees. -/
noncomputable def ι (K : CochainComplex A ℤ) (p : ℤ) : obj K p ⟶ K where
  f i := if hi : p ≤ i then (StupidTrunc.activeIso K p i hi).hom else 0
  comm' i j hij := by
    by_cases hi : p ≤ i
    · have hj : p ≤ j := by
        simp only [ComplexShape.up_Rel] at hij
        omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_epi (StupidTrunc.activeIso K p i hi).inv).1
      simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
        (StupidTrunc.d_viaActiveIso K p hi hj).symm
    · exact (StupidTrunc.termIsZero_of_lt K p i (lt_of_not_ge hi)).eq_of_src _ _

@[simp]
theorem ι_f_of_le (K : CochainComplex A ℤ) (p i : ℤ) (hi : p ≤ i) :
    (ι K p).f i = (StupidTrunc.activeIso K p i hi).hom := by
  dsimp [ι]
  rw [dif_pos hi]

/-- The canonical comparison from the higher to the lower cutoff. -/
noncomputable def comparison (K : CochainComplex A ℤ) {p q : ℤ} (hpq : p ≤ q) :
    obj K q ⟶ obj K p :=
  { f := fun i ↦
      if hi : q ≤ i then
        (StupidTrunc.activeIso K (q) i hi).hom ≫
          (StupidTrunc.activeIso K (p) i
            (hpq.trans hi)).inv
      else 0
    comm' := fun i j hij ↦ by
      by_cases hi : q ≤ i
      · have hpj : q ≤ j := by
          simp only [ComplexShape.up_Rel] at hij
          omega
        have hqi : p ≤ i := hpq.trans hi
        have hqj : p ≤ j := hpq.trans hpj
        have hqj_iso :
            StupidTrunc.activeIso K (p) j
                (hpq.trans hpj) =
              StupidTrunc.activeIso K (p) j hqj := by
          congr
        rw [dif_pos hi, dif_pos hpj]
        rw [hqj_iso]
        apply (cancel_mono
          (StupidTrunc.activeIso K (p) j hqj).hom).1
        simp only [Category.assoc]
        rw [StupidTrunc.d_viaActiveIso K (p) hqi hqj]
        simp only [Iso.inv_hom_id, Category.comp_id]
        rw [← StupidTrunc.d_viaActiveIso K (q) hi hpj]
        simp
      · rw [dif_neg hi]
        simp only [zero_comp]
        exact (StupidTrunc.termIsZero_of_lt K (q) i
          (lt_of_not_ge hi)).eq_of_src _ _ }

/-- The canonical map of stages induced by a cochain map. -/
noncomputable abbrev map {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    obj K p ⟶ obj L p :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntGE p)

/-- Naturality of the inclusion at any integer cutoff. -/
@[reassoc]
theorem map_comp_ι {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    map f p ≫ ι L p = ι K p ≫ f := by
  ext i
  by_cases hi : p ≤ i
  · simp only [HomologicalComplex.comp_f, ι_f_of_le K p i hi, ι_f_of_le L p i hi]
    simpa only [map, StupidTrunc.activeIso] using
      HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f
        (embeddingUpIntGE p) (StupidTrunc.toNatSub_eq p i hi)
  · exact (StupidTrunc.termIsZero_of_lt K p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Comparisons commute with inclusion into the original complex. -/
@[reassoc (attr := simp)]
theorem comparison_comp_ι (K : CochainComplex A ℤ) {p q : ℤ} (hpq : p ≤ q) :
    comparison K hpq ≫ ι K p = ι K q := by
  ext i
  by_cases hi : q ≤ i
  · simp only [HomologicalComplex.comp_f, comparison, dif_pos hi,
      ι_f_of_le K p i (hpq.trans hi), ι_f_of_le K q i hi, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · exact (StupidTrunc.termIsZero_of_lt K q i (lt_of_not_ge hi)).eq_of_src _ _

/-- A comparison is invertible in every retained degree. -/
theorem comparison_f_isIso (K : CochainComplex A ℤ) {p q : ℤ}
    (hpq : p ≤ q) (i : ℤ) (hi : q ≤ i) : IsIso ((comparison K hpq).f i) := by
  dsimp [comparison]
  rw [dif_pos hi]
  infer_instance

/-- Integer-cutoff comparisons are natural in the original cochain complex. -/
theorem comparison_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L)
    {p q : ℤ} (hpq : p ≤ q) :
    comparison K hpq ≫ map f p = map f q ≫ comparison L hpq := by
  ext i
  by_cases hi : q ≤ i
  · haveI : IsIso ((ι L p).f i) := by
      rw [ι_f_of_le L p i (hpq.trans hi)]
      infer_instance
    apply (cancel_mono ((ι L p).f i)).1
    simpa only [HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun g ↦ g.f i) (show
        (comparison K hpq ≫ map f p) ≫ ι L p =
          (map f q ≫ comparison L hpq) ≫ ι L p by
        rw [Category.assoc, map_comp_ι, ← Category.assoc, comparison_comp_ι,
          Category.assoc, comparison_comp_ι, map_comp_ι])
  · exact (StupidTrunc.termIsZero_of_lt K q i (lt_of_not_ge hi)).eq_of_src _ _

/-- The comparison at an equal cutoff is the identity. -/
@[simp]
theorem comparison_refl (K : CochainComplex A ℤ) (p : ℤ) :
    comparison K (le_refl p) = 𝟙 (obj K p) := by
  ext i
  by_cases hi : p ≤ i
  · simp [comparison, hi]
  · exact (StupidTrunc.termIsZero_of_lt K p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Comparisons compose along ordered integer cutoffs. -/
@[reassoc (attr := simp)]
theorem comparison_trans (K : CochainComplex A ℤ) {p q r : ℤ}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    comparison K hqr ≫ comparison K hpq = comparison K (hpq.trans hqr) := by
  ext i
  by_cases hi : r ≤ i
  · simp [HomologicalComplex.comp_f, comparison, hi, hqr.trans hi, Category.assoc]
  · exact (StupidTrunc.termIsZero_of_lt K r i (lt_of_not_ge hi)).eq_of_src _ _

end Cutoff

/-- The `n`th brutal stage in mathlib's `stupidTrunc` model. -/
@[stacks 0D8Z]
noncomputable abbrev obj (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  Cutoff.obj K (Tower.index n)

/-- The canonical comparison from the filtration-stage model to the `stupidTrunc` model. -/
@[stacks 0D8Z]
noncomputable abbrev stageIso (K : CochainComplex A ℤ) (n : ℕ) :
    Tower.obj K n ≅ obj K n :=
  Tower.truncIso K n

/-- The canonical inclusion of a `stupidTrunc` stage into the original complex. -/
@[stacks 0D8Z]
noncomputable def ι (K : CochainComplex A ℤ) (n : ℕ) : obj K n ⟶ K :=
  Cutoff.ι K (Tower.index n)

theorem succ_index_le (n : ℕ) : Tower.index (n + 1) ≤ Tower.index n := by
  simp [Tower.index, FilteredComplex.NegStage.index]

/-- The canonical map between consecutive `stupidTrunc` stages. -/
@[stacks 0D8Z]
noncomputable def step (K : CochainComplex A ℤ) (n : ℕ) :
    obj K n ⟶ obj K (n + 1) :=
  Cutoff.comparison K (succ_index_le n)

/-- The sequential diagram in the `stupidTrunc` model. -/
@[stacks 0D8Z]
noncomputable def diagram (K : CochainComplex A ℤ) : ℕ ⥤ CochainComplex A ℤ :=
  Functor.ofSequence (step K)

/-- Evaluating the `stupidTrunc` diagram at `n` gives its `n`th stage. -/
@[simp, stacks 0D8Z]
theorem diagram_obj (K : CochainComplex A ℤ) (n : ℕ) :
    (diagram K).obj n = obj K n := rfl

/-- The successor map in the `stupidTrunc` diagram is its declared transported comparison. -/
@[simp, stacks 0D8Z]
theorem diagram_step (K : CochainComplex A ℤ) (n : ℕ) :
    (diagram K).map (homOfLE (Nat.le_add_right n 1)) = step K n := by
  exact Functor.ofSequence_map_homOfLE_succ (step K) n

private theorem inclusion_active_step (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) :
    (ι K n).f i = (StupidTrunc.activeIso K (Tower.index n) i hi).hom := by
  exact Cutoff.ι_f_of_le K (Tower.index n) i hi

/-- Consecutive `stupidTrunc` stages are compatible with their inclusions into the original
complex. -/
@[reassoc (attr := simp), stacks 0D8Z]
theorem step_comp_ι (K : CochainComplex A ℤ) (n : ℕ) :
    step K n ≫ ι K (n + 1) = ι K n := by
  ext i
  by_cases hi : Tower.index n ≤ i
  · have hi' : Tower.index (n + 1) ≤ i := (succ_index_le n).trans hi
    have hi'_iso :
        StupidTrunc.activeIso K (Tower.index (n + 1)) i
            ((succ_index_le n).trans hi) =
          StupidTrunc.activeIso K (Tower.index (n + 1)) i hi' := by
      congr
    simp only [HomologicalComplex.comp_f, step, Cutoff.comparison, dif_pos hi,
      inclusion_active_step K (n + 1) i hi', inclusion_active_step K n i hi,
      Category.assoc]
    rw [hi'_iso]
    simp
  · exact (StupidTrunc.termIsZero_of_lt K (Tower.index n) i
      (lt_of_not_ge hi)).eq_of_src _ _

/-- The successor compatibility equation used to form the `stupidTrunc` cocone. -/
@[stacks 0D8Z]
theorem toConst_naturality (K : CochainComplex A ℤ) (n : ℕ) :
    (diagram K).map (homOfLE (Nat.le_add_right n 1)) ≫ ι K (n + 1) =
      ι K n ≫ ((Functor.const ℕ).obj K).map
        (homOfLE (Nat.le_add_right n 1)) := by
  rw [diagram_step]
  change step K n ≫ ι K (n + 1) = ι K n ≫ 𝟙 K
  rw [step_comp_ι, Category.comp_id]

/-- The canonical transformation from the `stupidTrunc` diagram to the constant original
complex. -/
@[stacks 0D8Z]
noncomputable def toConst (K : CochainComplex A ℤ) :
    diagram K ⟶ (Functor.const ℕ).obj K :=
  NatTrans.ofSequence (ι K) (toConst_naturality K)

/-- A component of the canonical transformation is the corresponding `stupidTrunc`
inclusion. -/
@[simp, stacks 0D8Z]
theorem toConst_app (K : CochainComplex A ℤ) (n : ℕ) :
    (toConst K).app n = ι K n := rfl

/-- The canonical cocone from the sequential `stupidTrunc` diagram to the original complex. -/
@[stacks 0D8Z]
noncomputable def cocone (K : CochainComplex A ℤ) : Cocone (diagram K) :=
  Cocone.mk K (toConst K)

/-- A leg of the canonical cocone is the corresponding `stupidTrunc` inclusion. -/
@[simp, stacks 0D8Z]
theorem cocone_ι_app (K : CochainComplex A ℤ) (n : ℕ) :
    (cocone K).ι.app n = ι K n := rfl

/-- A cochain map induces the termwise map between its `stupidTrunc` stages. -/
noncomputable abbrev mapApp {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    obj K n ⟶ obj L n :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntGE (Tower.index n))

/-- The transported inclusion agrees with the canonical term identification. -/
private theorem inclusion_active (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) :
    (ι K n).f i = (StupidTrunc.activeIso K (Tower.index n) i hi).hom := by
  exact Cutoff.ι_f_of_le K (Tower.index n) i hi

/-- Canonical truncation maps commute with the transported inclusions. -/
private theorem mapApp_comp_inclusion {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (n : ℕ) : mapApp f n ≫ ι L n = ι K n ≫ f := by
  ext i
  by_cases hi : Tower.index n ≤ i
  · simp only [HomologicalComplex.comp_f, inclusion_active K n i hi,
      inclusion_active L n i hi]
    simpa only [mapApp, StupidTrunc.activeIso] using
      HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f
        (embeddingUpIntGE (Tower.index n)) (StupidTrunc.toNatSub_eq (Tower.index n) i hi)
  · exact (StupidTrunc.termIsZero_of_lt K (Tower.index n) i
      (lt_of_not_ge hi)).eq_of_src _ _

/-- The transported successor maps are natural in the original cochain complex. -/
@[stacks 0D8Z]
theorem step_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    step K n ≫ mapApp f (n + 1) = mapApp f n ≫ step L n := by
  ext i
  by_cases hi : Tower.index n ≤ i
  · have hi' : Tower.index (n + 1) ≤ i :=
      (FilteredComplex.NegStage.index_anti (Nat.le_add_right n 1)).trans hi
    haveI : IsIso ((ι L (n + 1)).f i) := by
      rw [inclusion_active L (n + 1) i hi']
      infer_instance
    apply (cancel_mono ((ι L (n + 1)).f i)).1
    simpa only [HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun g ↦ g.f i) (show
        (step K n ≫ mapApp f (n + 1)) ≫ ι L (n + 1) =
          (mapApp f n ≫ step L n) ≫ ι L (n + 1) by
        rw [Category.assoc, mapApp_comp_inclusion, ← Category.assoc, step_comp_ι,
          Category.assoc, step_comp_ι, mapApp_comp_inclusion])
  · exact (StupidTrunc.termIsZero_of_lt K (Tower.index n) i
      (lt_of_not_ge hi)).eq_of_src _ _

/-- The successor naturality equation in the form expected by `NatTrans.ofSequence`. -/
@[stacks 0D8Z]
theorem map_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    (diagram K).map (homOfLE (Nat.le_add_right n 1)) ≫ mapApp f (n + 1) =
      mapApp f n ≫ (diagram L).map (homOfLE (Nat.le_add_right n 1)) := by
  simpa only [diagram_step, diagram_obj] using step_naturality f n

/-- A cochain map induces a natural transformation of `stupidTrunc` diagrams. -/
@[stacks 0D8Z]
noncomputable def map {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    diagram K ⟶ diagram L :=
  NatTrans.ofSequence (mapApp f) (map_naturality f)

/-- The component of a map of `stupidTrunc` diagrams is mathlib's canonical truncation map. -/
@[simp, stacks 0D8Z]
theorem map_app {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    (map f).app n = mapApp f n := rfl

/-- The `stupidTrunc` brutal tower map of an identity is the identity transformation. -/
@[simp, stacks 0D8Z]
theorem map_id (K : CochainComplex A ℤ) : map (𝟙 K) = 𝟙 (diagram K) := by
  apply NatTrans.ext
  funext n
  change mapApp (𝟙 K) n = 𝟙 (obj K n)
  exact HomologicalComplex.stupidTruncMap_id K (embeddingUpIntGE (Tower.index n))

/-- Maps of `stupidTrunc` diagrams preserve composition. -/
@[simp, stacks 0D8Z]
theorem map_comp {K L M : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    map (f ≫ g) = map f ≫ map g := by
  apply NatTrans.ext
  funext n
  change mapApp (f ≫ g) n = mapApp f n ≫ mapApp g n
  exact HomologicalComplex.stupidTruncMap_comp f g (embeddingUpIntGE (Tower.index n))

/-- Taking the sequential `stupidTrunc` diagram is functorial in the cochain complex. -/
@[stacks 0D8Z]
noncomputable def functor : CochainComplex A ℤ ⥤ (ℕ ⥤ CochainComplex A ℤ) where
  obj := diagram
  map := map
  map_id := map_id
  map_comp := map_comp

/-- Evaluating the transported truncation functor gives the `stupidTrunc` diagram. -/
@[simp, stacks 0D8Z]
theorem functor_obj (K : CochainComplex A ℤ) :
    (functor (A := A)).obj K = diagram K := rfl

/-- The map of the transported truncation functor is the canonical truncation-diagram map. -/
@[simp, stacks 0D8Z]
theorem functor_map {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (functor (A := A)).map f = map f := rfl

/-- A `stupidTrunc` stage vanishes strictly below its cutoff. -/
theorem isZero_X (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ) (hi : i < Tower.index n) :
    IsZero ((obj K n).X i) := by
  exact StupidTrunc.termIsZero_of_lt K (Tower.index n) i hi

/-- On a retained degree, the canonical inclusion is the standard term identification. -/
@[simp, stacks 0D8Z]
theorem ι_f_of_le (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) :
    (ι K n).f i = (StupidTrunc.activeIso K (Tower.index n) i hi).hom := by
  exact inclusion_active K n i hi

/-- Below the cutoff, the canonical inclusion vanishes. -/
@[simp, stacks 0D8Z]
theorem ι_f_of_lt (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : i < Tower.index n) :
    (ι K n).f i = 0 := by
  exact (isZero_X K n i hi).eq_of_src _ _

/-- On a degree retained by stage `n`, its inclusion into the original complex is an
isomorphism. -/
theorem ι_f_isIso (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) : IsIso ((ι K n).f i) := by
  rw [ι_f_of_le K n i hi]
  infer_instance

/-- On a degree retained by stage `n`, the successor map is transported from the identity on the
corresponding term of the original complex. -/
@[stacks 0D8Z]
theorem step_f_of_le (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) :
    (step K n).f i =
      (StupidTrunc.activeIso K (Tower.index n) i hi).hom ≫
        (StupidTrunc.activeIso K (Tower.index (n + 1)) i
          (succ_index_le n |>.trans hi)).inv := by
  dsimp [step, Cutoff.comparison]
  rw [dif_pos hi]

/-- Below the old cutoff, the successor map vanishes. -/
@[simp, stacks 0D8Z]
theorem step_f_of_lt (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : i < Tower.index n) :
    (step K n).f i = 0 := by
  exact (isZero_X K n i hi).eq_of_src _ _

/-- On a degree retained by stage `n`, the successor map is an isomorphism. -/
theorem step_f_isIso (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : Tower.index n ≤ i) : IsIso ((step K n).f i) := by
  rw [step_f_of_le K n i hi]
  infer_instance

/-- Maps of `stupidTrunc` diagrams commute with the canonical inclusions into the original
complexes. -/
@[reassoc, stacks 0D8Z]
theorem map_app_comp_ι {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    (map f).app n ≫ ι L n = ι K n ≫ f := by
  exact mapApp_comp_inclusion f n

/-- A map of transported truncation diagrams commutes with the transformations to the source
complexes. -/
@[stacks 0D8Z]
theorem map_comp_toConst {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    map f ≫ toConst L = toConst K ≫ (Functor.const ℕ).map f := by
  apply NatTrans.ext
  funext n
  change mapApp f n ≫ ι L n = ι K n ≫ f
  exact mapApp_comp_inclusion f n

namespace ToConst

/-- Naturality of the transported tower-to-constant transformation, stated on the functorial
owner. -/
@[stacks 0D8Z]
theorem naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (functor (A := A)).map f ≫ toConst L =
      toConst K ≫ (Functor.const ℕ).map f := by
  exact map_comp_toConst f

end ToConst

/-- The transported truncation inclusions form a natural transformation to the constant-diagram
functor. -/
@[stacks 0D8Z]
noncomputable def toConstNatTrans :
    functor (A := A) ⟶ (Functor.const ℕ : CochainComplex A ℤ ⥤ _) where
  app := toConst
  naturality := fun {K L} f ↦
    ToConst.naturality (A := A) (K := K) (L := L) f

/-- The component of the transported tower-to-constant natural transformation is its canonical
stage transformation. -/
@[simp, stacks 0D8Z]
theorem toConstNatTrans_app (K : CochainComplex A ℤ) :
    (toConstNatTrans (A := A)).app K = toConst K := rfl

end CategoryTheory.CochainComplex.Brutal.Trunc
