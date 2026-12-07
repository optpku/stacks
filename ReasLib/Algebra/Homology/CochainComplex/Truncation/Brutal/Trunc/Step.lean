module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Successive brutal truncations

This leaf owns the quotient piece and short exact row between two consecutive stages of the
canonical brutal truncation tower.  It is independent of derived categories and Postnikov
systems.
-/

@[expose] public section

open CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Cutoff

namespace Piece

/-- The single complex supported at the cutoff of the `n`th brutal truncation. -/
@[stacks 0D8Z "single piece of a brutal truncation"]
noncomputable abbrev obj (K : CochainComplex A ℤ) (p : ℤ) : CochainComplex A ℤ :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (p)).obj
    (K.X (p))

/-- The map of cutoff pieces induced by a cochain map. -/
noncomputable abbrev map {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    obj K p ⟶ obj L p :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (p)).map
    (f.f (p))

/-- The cutoff-piece map of an identity is an identity. -/
@[simp, stacks 0D8Z]
theorem map_id (K : CochainComplex A ℤ) (p : ℤ) : map (𝟙 K) p = 𝟙 (obj K p) := by simp [map]

/-- Cutoff-piece maps preserve composition. -/
@[simp, stacks 0D8Z]
theorem map_comp {K L M : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ M) (p : ℤ) :
    map (f ≫ g) p = map f p ≫ map g p := by simp [map]

/-- The cutoff belongs to the active range of its brutal truncation. -/
theorem cutoff_le (p : ℤ) : p ≤ p := by rfl

/-- The active cutoff component satisfies the side condition for a map to a single complex. -/
theorem π_condition (K : CochainComplex A ℤ) (p : ℤ) (i : ℤ)
    (hi : (ComplexShape.up ℤ).Rel i (p)) :
    (Cutoff.obj K p).d i (p) ≫
      (StupidTrunc.activeIso K (p)
        (p) (cutoff_le p)).hom = 0 := by
  have hlt : i < p := by
    simp only [ComplexShape.up_Rel] at hi
    omega
  exact (StupidTrunc.termIsZero_of_lt K p i hlt).eq_of_src _ _

/-- The canonical projection from a brutal stage to its newly exposed cutoff piece. -/
@[stacks 0D8Z "projection to a brutal truncation piece"]
noncomputable def π (K : CochainComplex A ℤ) (p : ℤ) : Cutoff.obj K p ⟶ obj K p :=
  HomologicalComplex.mkHomToSingle
    (StupidTrunc.activeIso K (p)
      (p) (cutoff_le p)).hom
    (π_condition K p)

/-- At the cutoff, `π` is the active-stage identification followed by the single-object
identification. -/
@[simp, stacks 0D8Z]
theorem π_f_cutoff (K : CochainComplex A ℤ) (p : ℤ) :
    (π K p).f (p) =
      (StupidTrunc.activeIso K (p)
        (p) (cutoff_le p)).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
          (p) (K.X (p))).inv := by
  exact HomologicalComplex.mkHomToSingle_f _ _

/-- Away from the cutoff, the projection to the single piece vanishes. -/
@[simp, stacks 0D8Z]
theorem π_f_of_ne (K : CochainComplex A ℤ) (p : ℤ) {i : ℤ}
    (hi : i ≠ p) : (π K p).f i = 0 := by
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p (K.X p) i hi).eq_of_tgt _ _

/-- Projection to the cutoff piece is natural in the cochain complex. -/
@[reassoc, stacks 0D8Z]
theorem π_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (p : ℤ) :
    Cutoff.map f p ≫ π L p = π K p ≫ map f p := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    simp only [HomologicalComplex.comp_f, π_f_cutoff, map,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
    have h := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f
      (embeddingUpIntGE p) (StupidTrunc.toNatSub_eq p p (cutoff_le p))
    simpa only [Cutoff.map, StupidTrunc.activeIso, Category.assoc] using
      congrArg (fun g => g ≫ (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) p (L.X p)).inv) h
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p
      (L.X p) i hi).eq_of_tgt _ _

end Piece

namespace Step

/-- A brutal transition followed by projection to the new cutoff piece is zero. -/
@[reassoc (attr := simp), stacks 0D8Z]
theorem step_comp_π (K : CochainComplex A ℤ) (p : ℤ) :
    comparison K (show p ≤ p + 1 by omega) ≫ Piece.π K p = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    have hlt : p < (p + 1) := by
      omega
    exact (StupidTrunc.termIsZero_of_lt K (p + 1) _ hlt).eq_of_src _ _
  · rw [HomologicalComplex.comp_f]
    simp [Piece.π, HomologicalComplex.mkHomToSingle, hi]

/-- Consecutive brutal stages and the newly exposed piece form a short complex. -/
@[stacks 0D8Z "successive brutal truncation row"]
noncomputable def shortComplex (K : CochainComplex A ℤ) (p : ℤ) :
    ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (comparison K (show p ≤ p + 1 by omega)) (Piece.π K p) (step_comp_π K p)

/-- A canonical splitting in each degree; it need not split the complexes. -/
noncomputable def degreewiseSplitting (K : CochainComplex A ℤ) (p i : ℤ) :
    ((shortComplex K p).map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).Splitting := by
  let S : ShortComplex A :=
    ShortComplex.mk ((comparison K (show p ≤ p + 1 by omega)).f i) ((Piece.π K p).f i) (by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun q => q.f i) (step_comp_π K p))
  change S.Splitting
  have hnew : p < (p + 1) := by
    omega
  by_cases hil : i < p
  · let hmid : IsZero ((Cutoff.obj K p).X i) :=
      StupidTrunc.termIsZero_of_lt K p i hil
    let hsrc : IsZero ((Cutoff.obj K (p + 1)).X i) :=
      StupidTrunc.termIsZero_of_lt K (p + 1) i (lt_of_lt_of_le hil hnew.le)
    let htgt : IsZero ((Piece.obj K p).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        (p) (K.X (p)) i
        (by exact ne_of_lt hil)
    let s : S.Splitting := {
      r := 0
      s := 0
      f_r := by
        change (comparison K (show p ≤ p + 1 by omega)).f i ≫ 0 = 𝟙 ((Cutoff.obj K (p + 1)).X i)
        exact (hsrc.eq_of_src _ _).symm
      s_g := by
        change 0 ≫ (Piece.π K p).f i = 𝟙 ((Piece.obj K p).X i)
        exact (htgt.eq_of_src _ _).symm
      id := by
        exact (hmid.eq_of_src _ _).symm }
    simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s
  · by_cases heq : i = p
    · subst i
      let hsrc : IsZero ((Cutoff.obj K (p + 1)).X (p)) :=
        StupidTrunc.termIsZero_of_lt K (p + 1) _ hnew
      let g := (Piece.π K p).f (p)
      haveI : IsIso g := by
        dsimp [g, Piece.π, Cutoff.Piece.π]
        rw [HomologicalComplex.mkHomToSingle_f]
        infer_instance
      let s₀ : (Piece.obj K p).X (p) ⟶
          (Cutoff.obj K p).X (p) := (asIso g).inv
      let s : S.Splitting := {
        r := 0
        s := s₀
        f_r := by
          change (comparison K (show p ≤ p + 1 by omega)).f (p) ≫ 0 =
            𝟙 ((Cutoff.obj K (p + 1)).X (p))
          exact (hsrc.eq_of_src _ _).symm
        s_g := by
          dsimp [s₀, g]
          change (asIso g).inv ≫ (asIso g).hom = 𝟙 _
          exact (asIso g).inv_hom_id
        id := by
          dsimp [s₀, g]
          rw [zero_comp, zero_add]
          change (asIso g).hom ≫ (asIso g).inv = 𝟙 _
          exact (asIso g).hom_inv_id }
      simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s
    · have hli : p < i := by omega
      have hold : (p + 1) ≤ i := by
        omega
      haveI : IsIso ((comparison K (show p ≤ p + 1 by omega)).f i) := comparison_f_isIso K (show p ≤ p + 1 by omega) i hold
      let e : (Cutoff.obj K (p + 1)).X i ≅ (Cutoff.obj K p).X i :=
        asIso ((comparison K (show p ≤ p + 1 by omega)).f i)
      let r₀ : (Cutoff.obj K p).X i ⟶ (Cutoff.obj K (p + 1)).X i :=
        e.inv
      let htgt : IsZero ((Piece.obj K p).X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
          (p) (K.X (p)) i
          (by exact ne_of_gt hli)
      let s : S.Splitting := {
        r := r₀
        s := 0
        f_r := by
          dsimp only [r₀]
          change e.hom ≫ e.inv = 𝟙 _
          exact e.hom_inv_id
        s_g := by
          change 0 ≫ (Piece.π K p).f i = 𝟙 ((Piece.obj K p).X i)
          exact (htgt.eq_of_src _ _).symm
        id := by
          have he : e.hom = (comparison K (show p ≤ p + 1 by omega)).f i := by rfl
          have hri : r₀ ≫ (comparison K (show p ≤ p + 1 by omega)).f i = 𝟙 _ := by
            dsimp only [r₀]
            rw [← he, e.inv_hom_id]
          change r₀ ≫ (comparison K (show p ≤ p + 1 by omega)).f i +
            (Piece.π K p).f i ≫ 0 = 𝟙 _
          simp only [hri, comp_zero, add_zero]
          rfl }
      simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s
  
/-- Consecutive integer-cutoff stages form a short exact sequence. -/
theorem shortExact (K : CochainComplex A ℤ) (p : ℤ) :
    (shortComplex K p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact (degreewiseSplitting K p i).shortExact

end Step

end Cutoff

namespace Piece

/-- The single complex supported at the cutoff of the `n`th brutal truncation. -/
@[stacks 0D8Z "single piece of a brutal truncation"]
noncomputable abbrev obj (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (Brutal.Tower.index n)).obj
    (K.X (Brutal.Tower.index n))

/-- The map of cutoff pieces induced by a cochain map. -/
noncomputable abbrev map {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    obj K n ⟶ obj L n :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (Brutal.Tower.index n)).map
    (f.f (Brutal.Tower.index n))

/-- The cutoff-piece map of an identity is an identity. -/
@[simp, stacks 0D8Z]
theorem map_id (K : CochainComplex A ℤ) (n : ℕ) : map (𝟙 K) n = 𝟙 (obj K n) := by simp [map]

/-- Cutoff-piece maps preserve composition. -/
@[simp, stacks 0D8Z]
theorem map_comp {K L M : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    map (f ≫ g) n = map f n ≫ map g n := by simp [map]

/-- The cutoff belongs to the active range of its brutal truncation. -/
theorem cutoff_le (n : ℕ) : Brutal.Tower.index n ≤ Brutal.Tower.index n := by rfl

/-- The active cutoff component satisfies the side condition for a map to a single complex. -/
theorem π_condition (K : CochainComplex A ℤ) (n : ℕ) (i : ℤ)
    (hi : (ComplexShape.up ℤ).Rel i (Brutal.Tower.index n)) :
    (Trunc.obj K n).d i (Brutal.Tower.index n) ≫
      (StupidTrunc.activeIso K (Brutal.Tower.index n)
        (Brutal.Tower.index n) (cutoff_le n)).hom = 0 := by
  have hlt : i < Brutal.Tower.index n := by
    simp only [ComplexShape.up_Rel] at hi
    omega
  exact (Trunc.isZero_X K n i hlt).eq_of_src _ _

/-- The canonical projection from a brutal stage to its newly exposed cutoff piece. -/
@[stacks 0D8Z "projection to a brutal truncation piece"]
noncomputable def π (K : CochainComplex A ℤ) (n : ℕ) : Trunc.obj K n ⟶ obj K n :=
  Cutoff.Piece.π K (Brutal.Tower.index n)

/-- At the cutoff, `π` is the active-stage identification followed by the single-object
identification. -/
@[simp, stacks 0D8Z]
theorem π_f_cutoff (K : CochainComplex A ℤ) (n : ℕ) :
    (π K n).f (Brutal.Tower.index n) =
      (StupidTrunc.activeIso K (Brutal.Tower.index n)
        (Brutal.Tower.index n) (cutoff_le n)).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
          (Brutal.Tower.index n) (K.X (Brutal.Tower.index n))).inv := by
  exact Cutoff.Piece.π_f_cutoff K (Brutal.Tower.index n)

/-- Away from the cutoff, the projection to the single piece vanishes. -/
@[simp, stacks 0D8Z]
theorem π_f_of_ne (K : CochainComplex A ℤ) (n : ℕ) {i : ℤ}
    (hi : i ≠ Brutal.Tower.index n) : (π K n).f i = 0 := by
  exact Cutoff.Piece.π_f_of_ne K (Brutal.Tower.index n) hi

/-- Projection to the cutoff piece is natural in the cochain complex. -/
@[reassoc, stacks 0D8Z]
theorem π_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    Trunc.mapApp f n ≫ π L n = π K n ≫ map f n := by
  exact Cutoff.Piece.π_naturality f (Brutal.Tower.index n)

end Piece

namespace Step

/-- A brutal transition followed by projection to the new cutoff piece is zero. -/
@[reassoc (attr := simp), stacks 0D8Z]
theorem step_comp_π (K : CochainComplex A ℤ) (n : ℕ) :
    Trunc.step K n ≫ Piece.π K (n + 1) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = Brutal.Tower.index (n + 1)
  · subst hi
    have hlt : Brutal.Tower.index (n + 1) < Brutal.Tower.index n := by
      simp [Brutal.Tower.index, FilteredComplex.NegStage.index]
    exact (Trunc.isZero_X K n _ hlt).eq_of_src _ _
  · rw [HomologicalComplex.comp_f]
    simp [Piece.π, HomologicalComplex.mkHomToSingle, hi]

/-- Consecutive brutal stages and the newly exposed piece form a short complex. -/
@[stacks 0D8Z "successive brutal truncation row"]
noncomputable def shortComplex (K : CochainComplex A ℤ) (n : ℕ) :
    ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (Trunc.step K n) (Piece.π K (n + 1)) (step_comp_π K n)

/-- The short complex of consecutive brutal stages is short exact. -/
@[stacks 0D8Z "successive brutal truncation short exact sequence"]
theorem shortExact (K : CochainComplex A ℤ) (n : ℕ) :
    (shortComplex K n).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let S : ShortComplex A :=
    ShortComplex.mk ((Trunc.step K n).f i) ((Piece.π K (n + 1)).f i) (by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun q => q.f i) (step_comp_π K n))
  have hnew : Brutal.Tower.index (n + 1) < Brutal.Tower.index n := by
    simp [Brutal.Tower.index, FilteredComplex.NegStage.index]
  rcases lt_trichotomy i (Brutal.Tower.index (n + 1)) with hil | rfl | hli
  · let hmid : IsZero ((Trunc.obj K (n + 1)).X i) :=
      Trunc.isZero_X K (n + 1) i hil
    let hsrc : IsZero ((Trunc.obj K n).X i) :=
      Trunc.isZero_X K n i (lt_of_lt_of_le hil hnew.le)
    let htgt : IsZero ((Piece.obj K (n + 1)).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        (Brutal.Tower.index (n + 1)) (K.X (Brutal.Tower.index (n + 1))) i
        (by exact ne_of_lt hil)
    let s : S.Splitting := {
      r := 0
      s := 0
      f_r := by
        change (Trunc.step K n).f i ≫ 0 = 𝟙 ((Trunc.obj K n).X i)
        exact (hsrc.eq_of_src _ _).symm
      s_g := by
        change 0 ≫ (Piece.π K (n + 1)).f i = 𝟙 ((Piece.obj K (n + 1)).X i)
        exact (htgt.eq_of_src _ _).symm
      id := by
        exact (hmid.eq_of_src _ _).symm }
    simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s.shortExact
  · let hsrc : IsZero ((Trunc.obj K n).X (Brutal.Tower.index (n + 1))) :=
      Trunc.isZero_X K n _ hnew
    let g := (Piece.π K (n + 1)).f (Brutal.Tower.index (n + 1))
    haveI : IsIso g := by
      dsimp [g, Piece.π, Cutoff.Piece.π]
      rw [HomologicalComplex.mkHomToSingle_f]
      infer_instance
    let s₀ : (Piece.obj K (n + 1)).X (Brutal.Tower.index (n + 1)) ⟶
        (Trunc.obj K (n + 1)).X (Brutal.Tower.index (n + 1)) := (asIso g).inv
    let s : S.Splitting := {
      r := 0
      s := s₀
      f_r := by
        change (Trunc.step K n).f (Brutal.Tower.index (n + 1)) ≫ 0 =
          𝟙 ((Trunc.obj K n).X (Brutal.Tower.index (n + 1)))
        exact (hsrc.eq_of_src _ _).symm
      s_g := by
        dsimp [s₀, g]
        change (asIso g).inv ≫ (asIso g).hom = 𝟙 _
        exact (asIso g).inv_hom_id
      id := by
        dsimp [s₀, g]
        rw [zero_comp, zero_add]
        change (asIso g).hom ≫ (asIso g).inv = 𝟙 _
        exact (asIso g).hom_inv_id }
    simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s.shortExact
  · have hold : Brutal.Tower.index n ≤ i := by
      simp [Brutal.Tower.index, FilteredComplex.NegStage.index] at hli ⊢
      omega
    haveI : IsIso ((Trunc.step K n).f i) := Trunc.step_f_isIso K n i hold
    let e : (Trunc.obj K n).X i ≅ (Trunc.obj K (n + 1)).X i :=
      asIso ((Trunc.step K n).f i)
    let r₀ : (Trunc.obj K (n + 1)).X i ⟶ (Trunc.obj K n).X i :=
      e.inv
    let htgt : IsZero ((Piece.obj K (n + 1)).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        (Brutal.Tower.index (n + 1)) (K.X (Brutal.Tower.index (n + 1))) i
        (by exact ne_of_gt hli)
    let s : S.Splitting := {
      r := r₀
      s := 0
      f_r := by
        dsimp only [r₀]
        change e.hom ≫ e.inv = 𝟙 _
        exact e.hom_inv_id
      s_g := by
        change 0 ≫ (Piece.π K (n + 1)).f i = 𝟙 ((Piece.obj K (n + 1)).X i)
        exact (htgt.eq_of_src _ _).symm
      id := by
        have he : e.hom = (Trunc.step K n).f i := by rfl
        have hri : r₀ ≫ (Trunc.step K n).f i = 𝟙 _ := by
          dsimp only [r₀]
          rw [← he, e.inv_hom_id]
        change r₀ ≫ (Trunc.step K n).f i +
          (Piece.π K (n + 1)).f i ≫ 0 = 𝟙 _
        simp only [hri, comp_zero, add_zero]
        rfl }
    simpa only [S, ShortComplex.map, shortComplex, HomologicalComplex.eval] using s.shortExact

end Step

end CategoryTheory.CochainComplex.Brutal.Trunc
