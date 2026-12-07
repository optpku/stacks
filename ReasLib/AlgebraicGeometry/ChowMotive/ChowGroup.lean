module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.ChowMotive.Functor
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import Mathlib.Algebra.Category.ModuleCat.Images

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u

namespace ChowMotive

variable {k : Type u} [Field k]

/-- The degree arithmetic used by the rational Chow realization. -/
theorem chowRealization_degree (i : ℤ) (X Y : Correspondence.GradedCategory k) :
    i + X.2 + (Y.2 - X.2) = i + Y.2 := by
  ring

/-- The degree-`i` rational Chow realization of graded correspondences.

An object `(X, m)` is sent to `CH^(i + m)(X) ⊗ ℚ`.  A correspondence acts by
the existing rational correspondence pushforward, followed by the canonical
transport to the target degree.
-/
def chowRealization (k : Type u) [Field k] (i : ℤ) :
    Correspondence.GradedCategory k ⥤ ModuleCat.{u + 1} ℚ where
  obj X := ModuleCat.of ℚ (RationalChowCohomology X.1.scheme (i + X.2))
  map {X Y} c := ModuleCat.ofHom
    ((castCohomologyDegree (chowRealization_degree i X Y)).comp
      (pushforward X.1.scheme Y.1.scheme (Y.2 - X.2) (i + X.2) c))
  map_id := sorry
  map_comp := sorry

/-- Computation of the degreewise Chow realization on a correspondence. -/
theorem chowRealization_map_apply (i : ℤ)
    {X Y : Correspondence.GradedCategory k} (c : X ⟶ Y)
    (alpha : RationalChowCohomology X.1.scheme (i + X.2)) :
    ((chowRealization k i).map c).hom alpha =
      castCohomologyDegree (chowRealization_degree i X Y)
        (pushforward X.1.scheme Y.1.scheme (Y.2 - X.2) (i + X.2) c alpha) :=
  rfl

/-- All Chow degrees together, retaining the original Tate index in each degree. -/
def gradedChowRealization (k : Type u) [Field k] :
    Correspondence.GradedCategory k ⥤ GradedObject ℤ (ModuleCat.{u + 1} ℚ) where
  obj X i := (chowRealization k i).obj X
  map c i := (chowRealization k i).map c
  map_id X := by
    funext i
    exact (chowRealization k i).map_id X
  map_comp c d := by
    funext i
    exact (chowRealization k i).map_comp c d

/-- The graded Chow action on motives uses the existing concrete projector-range owner. -/
def gradedChowKaroubiRealization (k : Type u) [Field k] :
    Karoubi (Correspondence.GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat.{u + 1} ℚ) :=
  projectorImageRealization (gradedChowRealization k)

/-- Evaluation on identity projectors recovers the original graded Chow action. -/
def gradedChowKaroubiEvaluation (k : Type u) [Field k] :
    toKaroubi (Correspondence.GradedCategory k) ⋙ gradedChowKaroubiRealization k ≅
      gradedChowRealization k :=
  projectorImageRealizationToKaroubiIso (gradedChowRealization k)

/-- The graded action in degree `i` is the established degreewise action. -/
theorem gradedChowRealization_map_apply {X Y : Correspondence.GradedCategory k}
    (c : X ⟶ Y) (i : ℤ)
    (alpha : RationalChowCohomology X.1.scheme (i + X.2)) :
    (((gradedChowRealization k).map c i).hom alpha) =
      ((chowRealization k i).map c).hom alpha := rfl

/-- The Karoubi action is the restriction of the original correspondence action. -/
theorem gradedChowKaroubiRealization_map_apply
    {M N : Karoubi (Correspondence.GradedCategory k)} (c : M ⟶ N) (i : ℤ)
    (alpha : (gradedChowKaroubiRealization k).obj M i) :
    ((((gradedChowKaroubiRealization k).map c i).hom alpha)).1 =
      ((chowRealization k i).map c.f).hom alpha.1 := rfl

/-- The evaluation comparison is inclusion of the identity projector's full range. -/
theorem gradedChowKaroubiEvaluation_hom_apply (X : Correspondence.GradedCategory k)
    (i : ℤ) (alpha : (gradedChowKaroubiRealization k).obj
      ((toKaroubi (Correspondence.GradedCategory k)).obj X) i) :
    (((gradedChowKaroubiEvaluation k).hom.app X i).hom alpha) = alpha.1 := rfl

/-- Compatibility name for the candidate's forward evaluation computation. -/
@[simp] theorem gradedChowKaroubiEvaluation_apply (k : Type u) [Field k]
    (X : Correspondence.GradedCategory k) (i : ℤ)
    (alpha : (gradedChowKaroubiRealization k).obj
      ((toKaroubi (Correspondence.GradedCategory k)).obj X) i) :
    ((gradedChowKaroubiEvaluation k).hom.app X i).hom alpha = alpha.1 := rfl

/-- The inverse evaluation comparison returns the same class with range membership. -/
theorem gradedChowKaroubiEvaluation_inv_apply (X : Correspondence.GradedCategory k)
    (i : ℤ) (alpha : (chowRealization k i).obj X) :
    ((((gradedChowKaroubiEvaluation k).inv.app X i).hom alpha)).1 = alpha := rfl

/-- The `i`th Chow group of a rational Chow motive is the image of its projector
under the concrete degree-`i` rational Chow realization. -/
def chowGroup (M : Karoubi (Correspondence.GradedCategory k)) (i : ℤ) :
    ModuleCat.{u + 1} ℚ :=
  ModuleCat.image ((chowRealization k i).map M.p)

/-- The carrier of a motive's Chow group is the range of its projector action. -/
theorem chowGroup_eq_range
    (M : Karoubi (Correspondence.GradedCategory k)) (i : ℤ) :
    chowGroup M i =
      ModuleCat.of ℚ (LinearMap.range ((chowRealization k i).map M.p).hom) :=
  rfl

/-- Each graded projector image is literally the already exported Chow group. -/
theorem gradedChowKaroubiRealization_obj (M : Karoubi (Correspondence.GradedCategory k))
    (i : ℤ) : (gradedChowKaroubiRealization k).obj M i = chowGroup M i := rfl

/-! Dimension matrices for the existing realization.  The Tate index is retained
on every stratum; consequently each block has degree `Y.2 - X.2`. -/

/-- Compatibility of the strata transport with the existing correspondence transport. -/
theorem strata_degreeCast_eq_castDegree
    {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {r s : ℤ} (h : r = s) (c : Rational X Y r) :
    Strata.degreeCast h c = castDegree h c := by
  rw [Strata.degreeCast_apply, castDegree_eq_transport]

/-- The dimension matrix after canonical transport of the correspondence degree.
The endpoints are the actual clopen dimension strata, with no choice of decomposition.
-/
def strataMatrixCastDegree
    {X Y : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] {r s : ℤ} (h : r = s)
    (c : Rational X Y r) :
    ∀ a : Strata.Index X, ∀ b : Strata.Index Y,
      Rational (Strata.object X a) (Strata.object Y b) s :=
  Strata.matrix X Y s (castDegree h c)

/-- Degree transport of the matrix is degree transport of each individual block. -/
theorem strataMatrixCastDegree_apply
    {X Y : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] {r s : ℤ} (h : r = s)
    (c : Rational X Y r) (a : Strata.Index X) (b : Strata.Index Y) :
    strataMatrixCastDegree h c a b = castDegree h (Strata.block X Y r a b c) := by
  cases h
  simp only [strataMatrixCastDegree, Strata.matrix, castDegree_eq_transport]

/-- Finite reassembly of the transported matrix recovers the transported correspondence. -/
theorem strataMatrixCastDegree_assemble
    {X Y : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] {r s : ℤ} (h : r = s)
    (c : Rational X Y r) :
    Strata.assemble X Y s (strataMatrixCastDegree h c) = castDegree h c :=
  Strata.assemble_matrix X Y s (castDegree h c)

/-- A stratum inherits the original object's Tate index. -/
def chowStratum (X : Correspondence.GradedCategory k) (a : Strata.Index X.1.scheme) :
    Correspondence.GradedCategory k :=
  Correspondence.GradedCategory.ofScheme (Strata.object X.1.scheme a) X.2

/-- The block correspondence is an actual morphism between the corresponding graded strata. -/
def chowMatrix {X Y : Correspondence.GradedCategory k} (c : X ⟶ Y)
    (a : Strata.Index X.1.scheme) (b : Strata.Index Y.1.scheme) :
    chowStratum X a ⟶ chowStratum Y b :=
  Strata.block X.1.scheme Y.1.scheme (Y.2 - X.2) a b c

/-- Finite reassembly of graded block morphisms, with no extra degree choices. -/
def chowMatrixAssemble {X Y : Correspondence.GradedCategory k}
    (c : ∀ a : Strata.Index X.1.scheme, ∀ b : Strata.Index Y.1.scheme,
      chowStratum X a ⟶ chowStratum Y b) : X ⟶ Y :=
  Strata.assemble X.1.scheme Y.1.scheme (Y.2 - X.2) c

theorem chowMatrixAssemble_chowMatrix {X Y : Correspondence.GradedCategory k}
    (c : X ⟶ Y) : chowMatrixAssemble (chowMatrix c) = c :=
  Strata.assemble_matrix X.1.scheme Y.1.scheme (Y.2 - X.2) c

theorem chowMatrix_chowMatrixAssemble {X Y : Correspondence.GradedCategory k}
    (c : ∀ a : Strata.Index X.1.scheme, ∀ b : Strata.Index Y.1.scheme,
      chowStratum X a ⟶ chowStratum Y b) :
    chowMatrix (chowMatrixAssemble c) = c :=
  Strata.matrix_assemble X.1.scheme Y.1.scheme (Y.2 - X.2) c

/-- The graded identity has the stratum identity on each diagonal block. -/
theorem chowMatrix_id_diag (X : Correspondence.GradedCategory k)
    (a : Strata.Index X.1.scheme) :
    chowMatrix (𝟙 X) a a = 𝟙 (chowStratum X a) := by
  change Strata.block X.1.scheme X.1.scheme (X.2 - X.2) a a
      (castDegree (GradedCategory.degree_id X.2) (rationalGraph (𝟙 X.1.scheme))) =
    castDegree (GradedCategory.degree_id X.2)
      (rationalGraph (𝟙 (Strata.object X.1.scheme a)))
  rw [← strata_degreeCast_eq_castDegree, Strata.block_degreeCast,
    Strata.block_identity_diag, strata_degreeCast_eq_castDegree]

/-- The graded identity has zero off the diagonal. -/
theorem chowMatrix_id_offDiag (X : Correspondence.GradedCategory k)
    (a b : Strata.Index X.1.scheme) (h : a ≠ b) :
    chowMatrix (𝟙 X) a b = 0 := by
  change Strata.block X.1.scheme X.1.scheme (X.2 - X.2) a b
      (castDegree (GradedCategory.degree_id X.2) (rationalGraph (𝟙 X.1.scheme))) = 0
  rw [← strata_degreeCast_eq_castDegree, Strata.block_degreeCast,
    Strata.block_identity_offDiag _ a b h, map_zero]

/-- Matrix multiplication for graded morphisms includes exactly the usual Tate degree cast. -/
theorem chowMatrix_comp {X Y Z : Correspondence.GradedCategory k}
    (c : X ⟶ Y) (d : Y ⟶ Z)
    (a : Strata.Index X.1.scheme) (e : Strata.Index Z.1.scheme) :
    chowMatrix (c ≫ d) a e =
      Strata.degreeCast (GradedCategory.degree_comp X.2 Y.2 Z.2)
        (∑ᶠ b : Strata.Index Y.1.scheme,
          composition (Strata.object X.1.scheme a) (Strata.object Y.1.scheme b)
            (Strata.object Z.1.scheme e) (Y.2 - X.2) (Z.2 - Y.2)
            (chowMatrix c a b) (chowMatrix d b e)) := by
  change strataMatrixCastDegree (GradedCategory.degree_comp X.2 Y.2 Z.2)
      (composition X.1.scheme Y.1.scheme Z.1.scheme (Y.2 - X.2) (Z.2 - Y.2) c d) a e = _
  rw [strataMatrixCastDegree_apply, Strata.block_composition,
    ← strata_degreeCast_eq_castDegree]
  simp only [chowMatrix]

/-- Chow restriction is the action of the clopen inclusion's contravariant graph. -/
def chowStrataRestrict (i : ℤ) (X : Correspondence.GradedCategory k)
    (a : Strata.Index X.1.scheme) :
    RationalChowCohomology X.1.scheme (i + X.2) →ₗ[ℚ]
      RationalChowCohomology (Strata.object X.1.scheme a) (i + X.2) :=
  (castCohomologyDegree (add_zero (i + X.2))).comp
    (pushforward X.1.scheme (Strata.object X.1.scheme a) 0 (i + X.2)
      (Strata.project X.1.scheme a))

/-- Extension by zero is the action of the clopen inclusion's covariant graph. -/
def chowStrataExtend (i : ℤ) (X : Correspondence.GradedCategory k)
    (a : Strata.Index X.1.scheme) :
    RationalChowCohomology (Strata.object X.1.scheme a) (i + X.2) →ₗ[ℚ]
      RationalChowCohomology X.1.scheme (i + X.2) :=
  (castCohomologyDegree (add_zero (i + X.2))).comp
    (pushforward (Strata.object X.1.scheme a) X.1.scheme 0 (i + X.2)
      (Strata.embed X.1.scheme a))

/-- Finite sum of the extensions of stratum Chow classes. -/
def chowStrataAssemble (i : ℤ) (X : Correspondence.GradedCategory k)
    (alpha : ∀ a : Strata.Index X.1.scheme,
      RationalChowCohomology (Strata.object X.1.scheme a) (i + X.2)) :
    RationalChowCohomology X.1.scheme (i + X.2) :=
  ∑ᶠ a : Strata.Index X.1.scheme, chowStrataExtend i X a (alpha a)

/-- The realization of a correspondence acts by its dimension matrix. -/
theorem chowRealization_matrix (i : ℤ) {X Y : Correspondence.GradedCategory k}
    (c : X ⟶ Y) (alpha : RationalChowCohomology X.1.scheme (i + X.2))
    (b : Strata.Index Y.1.scheme) :
    chowStrataRestrict i Y b (((chowRealization k i).map c).hom alpha) =
      ∑ᶠ a : Strata.Index X.1.scheme,
        ((chowRealization k i).map (chowMatrix c a b)).hom
          (chowStrataRestrict i X a alpha) := sorry

/-- The component Chow classes reassemble to the original class. -/
theorem chowStrataAssemble_restrict (i : ℤ) (X : Correspondence.GradedCategory k)
    (alpha : RationalChowCohomology X.1.scheme (i + X.2)) :
    chowStrataAssemble i X (fun a ↦ chowStrataRestrict i X a alpha) = alpha := sorry

/-- Restriction recovers each Chow class from the finite reassembly. -/
theorem chowStrataRestrict_assemble (i : ℤ) (X : Correspondence.GradedCategory k)
    (alpha : ∀ a : Strata.Index X.1.scheme,
      RationalChowCohomology (Strata.object X.1.scheme a) (i + X.2))
    (a : Strata.Index X.1.scheme) :
    chowStrataRestrict i X a (chowStrataAssemble i X alpha) = alpha a := sorry

end ChowMotive
