module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc.Step
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Complex
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Center.NegOnePow

/-!
# Postnikov towers from brutal truncations

This leaf turns the canonical brutal truncation tower of a cochain complex into a sequential
Postnikov tower in its derived category.  The unbounded construction owns the stages and their
triangles; boundedness above at zero is needed only for the right-end isomorphism.
-/

@[expose] public section

open CategoryTheory.Pretriangulated
open DerivedCategory
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.CochainComplex.Brutal.Derived.Postnikov

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Shifting a cutoff piece by its cutoff degree moves its unique term to degree zero. -/
theorem index_add_zero (n : ℕ) :
    Brutal.Tower.index n + (0 : ℤ) = Brutal.Tower.index n := by simp

/-- Consecutive negative cutoffs differ by one. -/
theorem index_succ_add_one (n : ℕ) :
    Brutal.Tower.index (n + 1) + (1 : ℤ) = Brutal.Tower.index n := by
  simp [Brutal.Tower.index, FilteredComplex.NegStage.index]

variable [HasDerivedCategory.{w} A]

/-- The `n`th object of the term row, concentrated in derived degree zero. -/
@[stacks 0D8Z "term object of the brutal Postnikov tower"]
noncomputable abbrev x (K : CochainComplex A ℤ) (n : ℕ) : DerivedCategory A :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).obj (K.X (Brutal.Tower.index n))

/-- A cochain map induces the map between the `n`th term objects. -/
noncomputable abbrev xMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    x K n ⟶ x L n :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).map (f.f (Brutal.Tower.index n))

/-- The term-object map of an identity is an identity. -/
@[simp]
theorem xMap_id (K : CochainComplex A ℤ) (n : ℕ) : xMap (𝟙 K) n = 𝟙 (x K n) := by simp [xMap]

/-- Term-object maps preserve composition. -/
@[simp]
theorem xMap_comp {K L M : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    xMap (f ≫ g) n = xMap f n ≫ xMap g n := by simp [xMap]

/-- The differential in the derived term row. -/
@[stacks 0D8Z "differential of the brutal Postnikov row"]
noncomputable abbrev d (K : CochainComplex A ℤ) (n : ℕ) : x K (n + 1) ⟶ x K n :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).map
    (K.d (Brutal.Tower.index (n + 1)) (Brutal.Tower.index n))

/-- The `n`th auxiliary object is the `n`th brutal stage shifted by its cutoff. -/
@[stacks 0D8Z "auxiliary object of the brutal Postnikov tower"]
noncomputable abbrev y (K : CochainComplex A ℤ) (n : ℕ) : DerivedCategory A :=
  (Q.obj (Trunc.obj K n))⟦Brutal.Tower.index n⟧

/-- A cochain map induces the map between the `n`th shifted brutal stages. -/
noncomputable def yMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    y K n ⟶ y L n :=
  (Q.map (Trunc.mapApp f n))⟦Brutal.Tower.index n⟧'

/-- The auxiliary-object map of an identity is an identity. -/
@[simp]
theorem yMap_id (K : CochainComplex A ℤ) (n : ℕ) : yMap (𝟙 K) n = 𝟙 (y K n) := by simp [yMap]

/-- Auxiliary-object maps preserve composition. -/
@[simp]
theorem yMap_comp {K L M : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    yMap (f ≫ g) n = yMap f n ≫ yMap g n := by simp [yMap]

/-- The shifted cutoff piece is canonically the corresponding degree-zero term object. -/
@[stacks 0D8Z]
noncomputable def xIso (K : CochainComplex A ℤ) (n : ℕ) :
    (Q.obj (Trunc.Piece.obj K n))⟦Brutal.Tower.index n⟧ ≅ x K n :=
  ((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
    (Brutal.Tower.index n) (index_add_zero n)).app (K.X (Brutal.Tower.index n))

namespace Stage

/-- The shifted and rotated derived triangle of two consecutive brutal stages. -/
@[stacks 0D8Z "triangle of consecutive brutal truncations"]
noncomputable def triangle (K : CochainComplex A ℤ) (n : ℕ) :
    Triangle (DerivedCategory A) :=
  ((shiftFunctor (Triangle (DerivedCategory A)) (Brutal.Tower.index (n + 1))).obj
    (DerivedCategory.triangleOfSES (Trunc.Step.shortExact K n))).rotate

/-- The first vertex of the stage triangle is the next auxiliary object, with the canonical
rotation sign. -/
noncomputable def leftIso (K : CochainComplex A ℤ) (n : ℕ) :
    (triangle K n).obj₁ ≅ y K (n + 1) :=
  (((-1) ^ (Brutal.Tower.index (n + 1)) : (CatCenter (DerivedCategory A))ˣ) • Iso.refl _)

/-- The third vertex of the stage triangle is the preceding auxiliary object.
The sign cancels the triangle-shift sign on the second edge, so that its composite
with `toX` is the original differential. -/
noncomputable def rightIso (K : CochainComplex A ℤ) (n : ℕ) :
    (triangle K n).obj₃ ≅ y K n :=
  ((shiftFunctorAdd' (DerivedCategory A) (Brutal.Tower.index (n + 1)) 1
    (Brutal.Tower.index n) (index_succ_add_one n)).app (Q.obj (Trunc.obj K n))).symm ≪≫
    (((-1) ^ (Brutal.Tower.index (n + 1)) : (CatCenter (DerivedCategory A))ˣ) • Iso.refl _)

end Stage

/-- The comparison from the shifted brutal stage to its degree-zero cutoff term. -/
@[stacks 0D8Z "comparison in the brutal Postnikov tower"]
noncomputable def toX (K : CochainComplex A ℤ) (n : ℕ) : y K n ⟶ x K n :=
  (Q.map (Trunc.Piece.π K n))⟦Brutal.Tower.index n⟧' ≫ (xIso K n).hom

/-- The map from the next term object to the preceding auxiliary object. -/
@[stacks 0D8Z "second map in the brutal Postnikov triangle"]
noncomputable def toNext (K : CochainComplex A ℤ) (n : ℕ) : x K (n + 1) ⟶ y K n :=
  (xIso K (n + 1)).inv ≫ (Stage.triangle K n).mor₂ ≫ (Stage.rightIso K n).hom

/-- The connecting map between consecutive auxiliary objects. -/
@[stacks 0D8Z "connecting map in the brutal Postnikov tower"]
noncomputable def connecting (K : CochainComplex A ℤ) (n : ℕ) :
    y K n ⟶ (y K (n + 1))⟦(1 : ℤ)⟧ :=
  (Stage.rightIso K n).inv ≫ (Stage.triangle K n).mor₃ ≫
    (shiftFunctor (DerivedCategory A) (1 : ℤ)).map (Stage.leftIso K n).hom

set_option backward.isDefEq.respectTransparency false in
private theorem stageTriangleIso_comm₁ (K : CochainComplex A ℤ) (n : ℕ) :
    (Stage.triangle K n).mor₁ ≫ (xIso K (n + 1)).hom =
      (Stage.leftIso K n).hom ≫ toX K (n + 1) := by
  have hleft : (Stage.leftIso K n).hom =
      (Brutal.Tower.index (n + 1)).negOnePow • 𝟙 (y K (n + 1)) := by
    change (𝟙 _ ≫ ((-1) ^ (Brutal.Tower.index (n + 1)) :
      (CatCenter (DerivedCategory A))ˣ).val.app _) = _
    rw [Category.id_comp]
    exact CatCenter.app_neg_one_zpow _ _
  change
    ((Brutal.Tower.index (n + 1)).negOnePow •
        (Q.map (Trunc.Piece.π K (n + 1)))⟦Brutal.Tower.index (n + 1)⟧') ≫
      (xIso K (n + 1)).hom = (Stage.leftIso K n).hom ≫ toX K (n + 1)
  simp only [Q_obj_single_obj, Int.negOnePow_neg, Nat.cast_add, Nat.cast_one,
    Linear.units_smul_comp, hleft, toX, smul_left_cancel_iff]
  exact (Category.id_comp _).symm

private theorem stageTriangleIso_comm₂ (K : CochainComplex A ℤ) (n : ℕ) :
    (Stage.triangle K n).mor₂ ≫ (Stage.rightIso K n).hom =
      (xIso K (n + 1)).hom ≫ toNext K n := by
  exact ((xIso K (n + 1)).hom_inv_id_assoc
    ((Stage.triangle K n).mor₂ ≫ (Stage.rightIso K n).hom)).symm

private theorem stageTriangleIso_comm₃ (K : CochainComplex A ℤ) (n : ℕ) :
    (Stage.triangle K n).mor₃ ≫ ((Stage.leftIso K n).hom)⟦(1 : ℤ)⟧' =
      (Stage.rightIso K n).hom ≫ connecting K n := by
  simp only [connecting, Iso.hom_inv_id_assoc]

private noncomputable def stageTriangleIso (K : CochainComplex A ℤ) (n : ℕ) :
    Stage.triangle K n ≅ Triangle.mk (toX K (n + 1)) (toNext K n) (connecting K n) :=
  Triangle.isoMk _ _ (Stage.leftIso K n) (xIso K (n + 1)) (Stage.rightIso K n)
    (stageTriangleIso_comm₁ K n) (stageTriangleIso_comm₂ K n)
      (stageTriangleIso_comm₃ K n)

/-- The right-end comparison is invertible when the source complex vanishes above degree zero. -/
@[stacks 0D8Z]
theorem base (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] : IsIso (toX K 0) := by
  letI : (Trunc.obj K 0).IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have hiIso : IsIso ((Trunc.ι K 0).f i) :=
      Trunc.ι_f_isIso K 0 i (by
        simpa [Brutal.Tower.index, FilteredComplex.NegStage.index] using hi.le)
    letI := hiIso
    exact (K.isZero_of_isStrictlyLE 0 i hi).of_iso (asIso ((Trunc.ι K 0).f i))
  have hπ : IsIso (Trunc.Piece.π K 0) := by
    letI : ∀ i, IsIso ((Trunc.Piece.π K 0).f i) := by
      intro i
      by_cases hi : i = 0
      · subst i
        change IsIso ((Trunc.Piece.π K 0).f (Brutal.Tower.index 0))
        rw [Trunc.Piece.π_f_cutoff]
        infer_instance
      · have ht : IsZero ((Trunc.Piece.obj K 0).X i) := by
          apply HomologicalComplex.isZero_single_obj_X
          simpa [Brutal.Tower.index, FilteredComplex.NegStage.index] using hi
        rcases lt_or_gt_of_ne hi with hneg | hpos
        · have hs : IsZero ((Trunc.obj K 0).X i) := by
            simpa [Brutal.Tower.index, FilteredComplex.NegStage.index] using
              (Trunc.isZero_X K 0 i (by
                simpa [Brutal.Tower.index, FilteredComplex.NegStage.index] using hneg))
          exact hs.isIso ht ((Trunc.Piece.π K 0).f i)
        · have hiIso : IsIso ((Trunc.ι K 0).f i) :=
            Trunc.ι_f_isIso K 0 i (by
              simpa [Brutal.Tower.index, FilteredComplex.NegStage.index] using hpos.le)
          letI := hiIso
          have hs : IsZero ((Trunc.obj K 0).X i) :=
            (K.isZero_of_isStrictlyLE 0 i (by omega)).of_iso
              (asIso ((Trunc.ι K 0).f i))
          exact hs.isIso ht ((Trunc.Piece.π K 0).f i)
    exact HomologicalComplex.Hom.isIso_of_components _
  letI := hπ
  change IsIso ((Q.map (Trunc.Piece.π K 0))⟦(0 : ℤ)⟧' ≫ (xIso K 0).hom)
  infer_instance

/-- Each shifted brutal stage row is a distinguished triangle. -/
@[stacks 0D8Z]
theorem distinguished (K : CochainComplex A ℤ) (n : ℕ) :
    Triangle.mk (toX K (n + 1)) (toNext K n) (connecting K n) ∈
      distTriang (DerivedCategory A) := by
  apply isomorphic_distinguished _
    (rot_of_distTriang _
      (Triangle.shift_distinguished _
        (DerivedCategory.triangleOfSES_distinguished (Trunc.Step.shortExact K n))
        (Brutal.Tower.index (n + 1)))) _
    (stageTriangleIso K n).symm

/-- The two finite edges of a stage triangle recover the differential of the term row. -/
@[reassoc, stacks 0D8Z]
theorem comp (K : CochainComplex A ℤ) (n : ℕ) :
    toNext K n ≫ toX K n = d K n := sorry

/-- The term-row differential is natural in the source complex. -/
@[reassoc, stacks 0D8Z]
theorem d_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    d K n ≫ xMap f n = xMap f (n + 1) ≫ d L n := by
  change
    (DerivedCategory.singleFunctor A (0 : ℤ)).map
        (K.d (Brutal.Tower.index (n + 1)) (Brutal.Tower.index n)) ≫
      (DerivedCategory.singleFunctor A (0 : ℤ)).map (f.f (Brutal.Tower.index n)) =
    (DerivedCategory.singleFunctor A (0 : ℤ)).map (f.f (Brutal.Tower.index (n + 1))) ≫
      (DerivedCategory.singleFunctor A (0 : ℤ)).map
        (L.d (Brutal.Tower.index (n + 1)) (Brutal.Tower.index n))
  rw [← (DerivedCategory.singleFunctor A (0 : ℤ)).map_comp,
    ← (DerivedCategory.singleFunctor A (0 : ℤ)).map_comp]
  exact congrArg (fun h => (DerivedCategory.singleFunctor A (0 : ℤ)).map h)
    (f.comm _ _).symm

/-- The stage-to-term comparison is natural in the source complex. -/
@[reassoc, stacks 0D8Z]
theorem toX_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    toX K n ≫ xMap f n = yMap f n ≫ toX L n := by
  have hx :
      (xIso K n).hom ≫ xMap f n =
        (Q.map (Trunc.Piece.map f n))⟦Brutal.Tower.index n⟧' ≫
          (xIso L n).hom := by
    change
      ((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
        (Brutal.Tower.index n) (index_add_zero n)).hom.app (K.X (Brutal.Tower.index n)) ≫
        (DerivedCategory.singleFunctor A 0).map (f.f (Brutal.Tower.index n)) =
      ((DerivedCategory.singleFunctor A (Brutal.Tower.index n)).map
        (f.f (Brutal.Tower.index n)))⟦Brutal.Tower.index n⟧' ≫
        ((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
          (Brutal.Tower.index n) (index_add_zero n)).hom.app (L.X (Brutal.Tower.index n))
    exact (((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
      (Brutal.Tower.index n) (index_add_zero n)).hom.naturality
      (f.f (Brutal.Tower.index n))).symm
  have hshift :
      (Q.map (Trunc.mapApp f n))⟦Brutal.Tower.index n⟧' ≫
          (Q.map (Trunc.Piece.π L n))⟦Brutal.Tower.index n⟧' =
        (Q.map (Trunc.Piece.π K n))⟦Brutal.Tower.index n⟧' ≫
          (Q.map (Trunc.Piece.map f n))⟦Brutal.Tower.index n⟧' := by
    simpa only [Functor.map_comp] using congrArg
      (fun h => (shiftFunctor (DerivedCategory A) (Brutal.Tower.index n)).map h)
      (congrArg Q.map (Trunc.Piece.π_naturality f n))
  rw [toX, yMap, toX, Category.assoc, hx]
  simpa only [Category.assoc] using congrArg (fun q => q ≫ (xIso L n).hom) hshift.symm

/-- The canonical map of short exact truncation rows, shifted and rotated. -/
private noncomputable def stageMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    Stage.triangle K n ⟶ Stage.triangle L n :=
  (rotate (DerivedCategory A)).map
    ((shiftFunctor (Triangle (DerivedCategory A)) (Brutal.Tower.index (n + 1))).map
      (DerivedCategory.triangleOfSES.map (Trunc.Step.shortExact K n)
        (Trunc.Step.shortExact L n)
        { τ₁ := Trunc.mapApp f n
          τ₂ := Trunc.mapApp f (n + 1)
          τ₃ := Trunc.Piece.map f (n + 1)
          comm₁₂ := (Trunc.step_naturality f n).symm
          comm₂₃ := Trunc.Piece.π_naturality f (n + 1) }))

private theorem xIso_inv_naturality {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (n : ℕ) :
    (xIso K n).inv ≫ (Q.map (Trunc.Piece.map f n))⟦Brutal.Tower.index n⟧' =
      xMap f n ≫ (xIso L n).inv := by
  change
    ((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
      (Brutal.Tower.index n) (index_add_zero n)).inv.app _ ≫
      ((DerivedCategory.singleFunctor A (Brutal.Tower.index n)).map
        (f.f (Brutal.Tower.index n)))⟦Brutal.Tower.index n⟧' = _
  exact (((DerivedCategory.singleFunctors A).shiftIso (Brutal.Tower.index n) 0
    (Brutal.Tower.index n) (index_add_zero n)).inv.naturality
      (f.f (Brutal.Tower.index n))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightIso_hom_naturality {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (n : ℕ) :
    (Stage.rightIso K n).hom ≫ yMap f n =
      (stageMap f n).hom₃ ≫ (Stage.rightIso L n).hom := by
  let e := shiftFunctorAdd' (DerivedCategory A) (Brutal.Tower.index (n + 1)) 1
    (Brutal.Tower.index n) (index_succ_add_one n)
  let s := ((-1) ^ (Brutal.Tower.index (n + 1)) : (CatCenter (DerivedCategory A))ˣ)
  have he : e.inv.app (Q.obj (Trunc.obj K n)) ≫ yMap f n =
      (stageMap f n).hom₃ ≫ e.inv.app (Q.obj (Trunc.obj L n)) :=
    (e.inv.naturality (Q.map (Trunc.mapApp f n))).symm
  have hs : s.val.app _ ≫ yMap f n = yMap f n ≫ s.val.app _ :=
    (s.val.naturality (yMap f n)).symm
  change (e.inv.app (Q.obj (Trunc.obj K n)) ≫ (𝟙 _ ≫ s.val.app (y K n))) ≫
      yMap f n =
    (stageMap f n).hom₃ ≫
      (e.inv.app (Q.obj (Trunc.obj L n)) ≫ (𝟙 _ ≫ s.val.app (y L n)))
  simp only [Category.id_comp, Category.assoc]
  rw [hs]
  simpa only [Category.assoc] using
    congrArg (fun q => q ≫ s.val.app (y L n)) he

private theorem leftIso_hom_naturality {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (n : ℕ) :
    (Stage.leftIso K n).hom ≫ yMap f (n + 1) =
      (stageMap f n).hom₁ ≫ (Stage.leftIso L n).hom := by
  change (𝟙 _ ≫ ((-1) ^ (Brutal.Tower.index (n + 1)) :
    (CatCenter (DerivedCategory A))ˣ).val.app _) ≫ yMap f (n + 1) =
      yMap f (n + 1) ≫ (𝟙 _ ≫ ((-1) ^ (Brutal.Tower.index (n + 1)) :
        (CatCenter (DerivedCategory A))ˣ).val.app _)
  simp only [Category.id_comp]
  exact (((-1) ^ (Brutal.Tower.index (n + 1)) :
    (CatCenter (DerivedCategory A))ˣ).val.naturality (yMap f (n + 1))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The second stage map is natural in the source complex. -/
@[reassoc, stacks 0D8Z]
theorem toNext_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    toNext K n ≫ yMap f n = xMap f (n + 1) ≫ toNext L n := by
  have hx : (xIso K (n + 1)).inv ≫ (stageMap f n).hom₂ =
      xMap f (n + 1) ≫ (xIso L (n + 1)).inv :=
    xIso_inv_naturality f (n + 1)
  simp only [toNext, Category.assoc]
  rw [rightIso_hom_naturality, ← Category.assoc (Stage.triangle K n).mor₂,
    (stageMap f n).comm₂, Category.assoc, ← Category.assoc (xIso K (n + 1)).inv,
    hx]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The connecting map is natural in the source complex. -/
@[reassoc, stacks 0D8Z]
theorem connecting_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    connecting K n ≫ (shiftFunctor (DerivedCategory A) (1 : ℤ)).map (yMap f (n + 1)) =
      yMap f n ≫ connecting L n := by
  apply (cancel_epi (Stage.rightIso K n).hom).1
  rw [← Category.assoc (Stage.rightIso K n).hom (yMap f n),
    rightIso_hom_naturality]
  simp only [connecting, Iso.hom_inv_id_assoc, Category.assoc]
  rw [← Functor.map_comp, leftIso_hom_naturality, Functor.map_comp,
    ← Category.assoc, (stageMap f n).comm₃]
  simp only [Category.assoc]

/-- The sequential Postnikov tower canonically attached to a complex concentrated in degrees
at most zero. -/
@[stacks 0D8Z "Postnikov tower of a bounded-above cochain complex"]
noncomputable def tower (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] :
    PostnikovSystem.Tower (DerivedCategory A) where
  X := x K
  d := d K
  Y := y K
  toX := toX K
  toNext := toNext K
  connecting := connecting K
  base := base K
  distinguished := distinguished K
  comp := comp K

/-- A cochain map between complexes concentrated in degrees at most zero induces a morphism of
their canonical Postnikov towers. -/
@[stacks 0D8Z "functoriality of the brutal Postnikov tower"]
noncomputable def map {K L : CochainComplex A ℤ} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]
    (f : K ⟶ L) : (tower K).Hom (tower L) :=
  PostnikovSystem.Tower.Hom.homMk (xMap f) (yMap f) (d_naturality f)
    (toX_naturality f) (toNext_naturality f) (connecting_naturality f)

/-- The row-object component of the induced tower morphism is the canonical term-object map. -/
@[simp, stacks 0D8Z]
theorem map_xMap {K L : CochainComplex A ℤ} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]
    (f : K ⟶ L) (n : ℕ) : (map f).xMap n = xMap f n := rfl

/-- The auxiliary component of the induced tower morphism is the shifted truncation map. -/
@[simp, stacks 0D8Z]
theorem map_yMap {K L : CochainComplex A ℤ} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]
    (f : K ⟶ L) (n : ℕ) : (map f).yMap n = yMap f n := rfl

/-- The identity cochain map induces the identity tower morphism. -/
@[simp]
theorem map_id (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] :
    map (𝟙 K) = PostnikovSystem.Tower.Hom.id (tower K) := by
  apply PostnikovSystem.Tower.Hom.ext
  · intro n
    change xMap (𝟙 K) n = 𝟙 (x K n)
    exact xMap_id K n
  · intro n
    change yMap (𝟙 K) n = 𝟙 (y K n)
    exact yMap_id K n

/-- The tower morphism construction preserves composition. -/
@[simp]
theorem map_comp {K L M : CochainComplex A ℤ}
    [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] [M.IsStrictlyLE 0]
    (f : K ⟶ L) (g : L ⟶ M) :
    map (f ≫ g) = PostnikovSystem.Tower.Hom.comp (map f) (map g) := by
  apply PostnikovSystem.Tower.Hom.ext
  · intro n
    change xMap (f ≫ g) n = xMap f n ≫ xMap g n
    exact xMap_comp f g n
  · intro n
    change yMap (f ≫ g) n = yMap f n ≫ yMap g n
    exact yMap_comp f g n

namespace Finite

/-- The tower index represented by a position in a reversed finite row. -/
abbrev index {n : ℕ} (i : Fin n) : ℕ := PostnikovSystem.Tower.Finite.index i

/-- The reversed finite row cut out from the brutal Postnikov tower. -/
@[stacks 0D8Z "finite row of the brutal Postnikov tower"]
noncomputable abbrev row (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] (n : ℕ) :=
  (tower K).row n

/-- The finite Postnikov system cut out from the brutal Postnikov tower. -/
@[stacks 0D8Z "finite brutal Postnikov system"]
noncomputable abbrev system (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] (n : ℕ) :=
  (tower K).finite n

/-- A cochain map induces a morphism between every pair of finite brutal Postnikov systems. -/
@[stacks 0D8Z]
noncomputable abbrev map {K L : CochainComplex A ℤ}
    [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (f : K ⟶ L) (n : ℕ) :=
  (Postnikov.map f).finite n

/-- A finite-row object is the corresponding degree-zero term object. -/
@[simp, stacks 0D8Z]
theorem rowObj (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin (n + 1)) : (row K n).obj i = x K (index i) := by
  exact PostnikovSystem.Tower.Finite.rowObj (tower K) n i

/-- A finite-system auxiliary object is the corresponding shifted brutal stage. -/
@[simp, stacks 0D8Z]
theorem auxObj (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin (n + 1)) : system K n i = y K (index i) := by
  exact PostnikovSystem.Tower.Finite.auxObj (tower K) n i

/-- A component of the induced finite-row morphism is the corresponding term-object map. -/
@[simp, stacks 0D8Z]
theorem map_row_app {K L : CochainComplex A ℤ}
    [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (f : K ⟶ L)
    (n : ℕ) (i : Fin (n + 1)) :
    ((Postnikov.map f).row n).app i =
      eqToHom (rowObj K n i) ≫ xMap f (index i) ≫ eqToHom (rowObj L n i).symm := by
  exact PostnikovSystem.Tower.Hom.row_app (Postnikov.map f) n i

/-- An auxiliary component of the induced finite-system morphism is the corresponding shifted
truncation map. -/
@[simp, stacks 0D8Z]
theorem map_yMap {K L : CochainComplex A ℤ}
    [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (f : K ⟶ L)
    (n : ℕ) (i : Fin (n + 1)) :
    (map f n).yMap i =
      eqToHom (auxObj K n i) ≫ yMap f (index i) ≫ eqToHom (auxObj L n i).symm := by
  exact PostnikovSystem.Tower.Hom.finite_yMap (Postnikov.map f) n i

/-- The source of a finite-row arrow is the next term object. -/
@[simp]
theorem rowSource (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) : (row K n).obj i.castSucc = x K (index i + 1) := by
  exact PostnikovSystem.Tower.Finite.rowSource (tower K) n i

/-- The target of a finite-row arrow is its indexed term object. -/
@[simp]
theorem rowTarget (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) : (row K n).obj i.succ = x K (index i) := by
  exact PostnikovSystem.Tower.Finite.rowTarget (tower K) n i

/-- The source auxiliary object of a finite stage is the next shifted brutal stage. -/
@[simp]
theorem auxSource (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) : system K n i.castSucc = y K (index i + 1) := by
  exact PostnikovSystem.Tower.Finite.auxSource (tower K) n i

/-- The target auxiliary object of a finite stage is its indexed shifted brutal stage. -/
@[simp]
theorem auxTarget (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) : system K n i.succ = y K (index i) := by
  exact PostnikovSystem.Tower.Finite.auxTarget (tower K) n i

/-- A finite-row map is the corresponding differential, up to endpoint transports. -/
@[stacks 0D8Z]
theorem rowMap (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) :
    (row K n).map' i.1 (i.1 + 1) =
      eqToHom (rowSource K n i) ≫ d K (index i) ≫
        eqToHom (rowTarget K n i).symm := by
  exact PostnikovSystem.Tower.Finite.rowMap (tower K) n i

/-- A finite-system comparison is the corresponding tower comparison. -/
@[stacks 0D8Z]
theorem toX (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin (n + 1)) :
    (system K n).toX i =
      eqToHom (auxObj K n i) ≫
        _root_.CategoryTheory.CochainComplex.Brutal.Derived.Postnikov.toX K (index i) ≫
          eqToHom (rowObj K n i).symm := by
  exact PostnikovSystem.Tower.Finite.toX (tower K) n i

/-- A finite-system second map is the corresponding tower map. -/
@[stacks 0D8Z]
theorem toNext (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) :
    (system K n).toNext i =
      eqToHom (rowSource K n i) ≫
        _root_.CategoryTheory.CochainComplex.Brutal.Derived.Postnikov.toNext K (index i) ≫
          eqToHom (auxTarget K n i).symm := by
  exact PostnikovSystem.Tower.Finite.toNext (tower K) n i

/-- A finite-system connecting map is the corresponding tower connecting map. -/
@[stacks 0D8Z]
theorem connecting (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) :
    (system K n).connecting i =
      eqToHom (auxTarget K n i) ≫
        _root_.CategoryTheory.CochainComplex.Brutal.Derived.Postnikov.connecting K
          (index i) ≫ (eqToHom (auxSource K n i).symm)⟦(1 : ℤ)⟧' := by
  exact PostnikovSystem.Tower.Finite.connecting (tower K) n i

/-- Every triangle in a finite brutal Postnikov system is distinguished. -/
@[stacks 0D8Z]
theorem distinguished (K : CochainComplex A ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : Fin n) : (system K n).triangle i ∈ distTriang (DerivedCategory A) := by
  exact CategoryTheory.PostnikovSystem.triangle_distinguished (system K n) i

/-- Every finite term row cut out from a brutal Postnikov tower is a complex. -/
@[stacks 0D8Z]
theorem isComplex (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] (n : ℕ) :
    (row K n).IsComplex := by
  exact PostnikovSystem.Tower.Finite.isComplex (tower K) n

end Finite

end CategoryTheory.CochainComplex.Brutal.Derived.Postnikov
