module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckUniverse
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Attachment by represented cells

For a map F → K, a cell in degree n consists of an actual site object U and
sections x ∈ Kⁿ(U), y ∈ Fⁿ⁺¹(U), with dx = φy and dy = 0. We take the
coproduct of the represented free modules on these objects, not the pointwise
free presheaf on a presheaf of labels. This is the single attachment used in
represented-generator resolutions (compare Stacks, sites-cohomology,
lemma-resolution-by-direct-sums-extensions-by-zero).

The site objects live in u, arrows in v, coefficients in r and sections in w.
Only arrows and coefficients require UnivLE (max v r) w. The labels live in
max u w; we require exactly their Small.{w} bound, degree by degree. For
example Small.{w} C suffices, since each fibre consists of two w-small
sections and proof fields. No bound on a successor universe is used.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u v r w

namespace PresheafOfModules.RepresentedCell

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}

abbrev Complex (R : Cᵒᵖ ⥤ RingCat.{r}) :=
  CochainComplex (PresheafOfModules.{w} R) ℤ

variable {F K : CochainComplex (PresheafOfModules.{w} R) ℤ} (φ : F ⟶ K)

/-- Local attaching data at the specified site object. -/
structure Cell (n : ℤ) (U : C) : Type w where
  x : (K.X n).obj (op U)
  y : (F.X (n + 1)).obj (op U)
  dx : (K.d n (n + 1)).app (op U) x = (φ.f (n + 1)).app (op U) y
  dy : (F.d (n + 1) ((n + 1) + 1)).app (op U) y = 0

/-- Each label retains its actual site object and both coordinates. -/
abbrev Label (n : ℤ) := Σ U : C, Cell φ n U

variable [UnivLE.{max v r, w}] [∀ n : ℤ, Small.{w} (Label φ n)]

/-- The represented summand indexed by a shrunken literal label. -/
def summand (n : ℤ) (a : Shrink.{w} (Label φ n)) : PresheafOfModules.{w} R :=
  freeRepresentableOfUnivLE R ((equivShrink.{w} (Label φ n)).symm a).1

/-- The coproduct of represented generators; no pointwise free functor occurs. -/
def freeCells (n : ℤ) : PresheafOfModules.{w} R := ∐ summand φ n

/-- Coordinate maps are the explicit inverse of represented evaluation. -/
def evaluateX (n : ℤ) : freeCells φ n ⟶ K.X n :=
  Sigma.desc fun a ↦ (freeRepresentableOfUnivLEEquiv R).symm
    ((equivShrink.{w} (Label φ n)).symm a).2.x

def evaluateY (n : ℤ) : freeCells φ n ⟶ F.X (n + 1) :=
  Sigma.desc fun a ↦ (freeRepresentableOfUnivLEEquiv R).symm
    ((equivShrink.{w} (Label φ n)).symm a).2.y

/-- The universal generator of a represented free presheaf (identity arrow). -/
def unitSection (U : C) : (freeRepresentableOfUnivLE R U).obj (op U) :=
  freeRepresentableOfUnivLEEquiv R (𝟙 (freeRepresentableOfUnivLE R U))

/-- A concrete generator section of the coproduct. -/
def generator (n : ℤ) (a : Shrink.{w} (Label φ n)) :
    (freeCells φ n).obj (op ((equivShrink.{w} (Label φ n)).symm a).1) :=
  (Sigma.ι (summand φ n) a).app _
    (unitSection ((equivShrink.{w} (Label φ n)).symm a).1)

/-- Evaluation of a morphism on the identity-arrow generator. -/
theorem map_unitSection {M : PresheafOfModules.{w} R} (U : C)
    (f : freeRepresentableOfUnivLE R U ⟶ M) :
    f.app (op U) (unitSection (R := R) U) = freeRepresentableOfUnivLEEquiv R f := by
  simpa only [unitSection, Category.id_comp] using
    (freeRepresentableOfUnivLEEquiv_comp R (𝟙 _) f).symm

@[simp] theorem evaluateX_generator (n : ℤ) (a : Shrink.{w} (Label φ n)) :
    (evaluateX φ n).app _ (generator φ n a) =
      ((equivShrink.{w} (Label φ n)).symm a).2.x := by
  change freeRepresentableOfUnivLEEquiv R
    (Sigma.ι (summand φ n) a ≫ evaluateX φ n) = _
  simp only [evaluateX, Sigma.ι_desc, Equiv.apply_symm_apply]

@[simp] theorem evaluateY_generator (n : ℤ) (a : Shrink.{w} (Label φ n)) :
    (evaluateY φ n).app _ (generator φ n a) =
      ((equivShrink.{w} (Label φ n)).symm a).2.y := by
  change freeRepresentableOfUnivLEEquiv R
    (Sigma.ι (summand φ n) a ≫ evaluateY φ n) = _
  simp only [evaluateY, Sigma.ι_desc, Equiv.apply_symm_apply]

theorem evaluateX_d (n : ℤ) :
    evaluateX φ n ≫ K.d n (n + 1) = evaluateY φ n ≫ φ.f (n + 1) := by
  apply Sigma.hom_ext
  intro a
  apply (freeRepresentableOfUnivLEEquiv R).injective
  simp only [← Category.assoc, evaluateX, evaluateY, Sigma.ι_desc,
    freeRepresentableOfUnivLEEquiv_comp, Equiv.apply_symm_apply]
  exact ((equivShrink.{w} (Label φ n)).symm a).2.dx

theorem evaluateY_d (n : ℤ) :
    evaluateY φ n ≫ F.d (n + 1) ((n + 1) + 1) = 0 := by
  apply Sigma.hom_ext
  intro a
  apply (freeRepresentableOfUnivLEEquiv R).injective
  rw [← Category.assoc]
  simp only [evaluateY, Sigma.ι_desc, freeRepresentableOfUnivLEEquiv_comp,
    Equiv.apply_symm_apply, comp_zero]
  change _ = (0 : _)
  exact ((equivShrink.{w} (Label φ n)).symm a).2.dy

def nextTerm (n : ℤ) : PresheafOfModules.{w} R := F.X n ⊞ freeCells φ n

/-- Old differential and the boundary coordinate, with zero new component. -/
def nextDifferential (n : ℤ) : nextTerm φ n ⟶ nextTerm φ (n + 1) :=
  biprod.desc (F.d n (n + 1) ≫ biprod.inl) (evaluateY φ n ≫ biprod.inl)

theorem nextDifferential_sq (n : ℤ) :
    nextDifferential φ n ≫ nextDifferential φ (n + 1) = 0 := by
  dsimp only [nextDifferential, nextTerm]
  apply biprod.hom_ext'
  · rw [← Category.assoc, biprod.inl_desc, Category.assoc, biprod.inl_desc,
      ← Category.assoc, F.d_comp_d, zero_comp]
    exact comp_zero.symm
  · rw [← Category.assoc, biprod.inr_desc, Category.assoc, biprod.inl_desc,
      ← Category.assoc, evaluateY_d, zero_comp]
    exact comp_zero.symm

def nextComplex : Complex R :=
  CochainComplex.of (nextTerm φ) (nextDifferential φ) (nextDifferential_sq φ)

def nextAugmentation : nextComplex φ ⟶ K where
  f n := biprod.desc (φ.f n) (evaluateX φ n)
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [nextComplex]
    rw [CochainComplex.of_d]
    dsimp only [nextDifferential, nextTerm]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, ← Category.assoc, biprod.inl_desc,
        Category.assoc, biprod.inl_desc]
      exact φ.comm i (i + 1)
    · rw [← Category.assoc, biprod.inr_desc, ← Category.assoc, biprod.inr_desc,
        Category.assoc, biprod.inl_desc]
      exact evaluateX_d φ i

def inclusion : F ⟶ nextComplex φ where
  f _ := biprod.inl
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [nextComplex]
    rw [CochainComplex.of_d]
    exact biprod.inl_desc _ _

theorem inclusion_augmentation : inclusion φ ≫ nextAugmentation φ = φ := by
  ext n : 1
  exact biprod.inl_desc (φ.f n) (evaluateX φ n)

/-- The augmentation of an attached identity-arrow generator is x. -/
theorem augmentation_generator (n : ℤ) (a : Shrink.{w} (Label φ n)) :
    ((biprod.inr : freeCells φ n ⟶ nextTerm φ n) ≫ (nextAugmentation φ).f n).app _
      (generator φ n a) = ((equivShrink.{w} (Label φ n)).symm a).2.x := by
  rw [show (nextAugmentation φ).f n = biprod.desc (φ.f n) (evaluateX φ n) from rfl,
    biprod.inr_desc]
  exact evaluateX_generator φ n a

/-- The differential of an attached generator is its prescribed old cycle y. -/
theorem differential_generator (n : ℤ) (a : Shrink.{w} (Label φ n)) :
    ((biprod.inr : freeCells φ n ⟶ nextTerm φ n) ≫ nextDifferential φ n).app _
      (generator φ n a) =
    (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app _
      ((equivShrink.{w} (Label φ n)).symm a).2.y := by
  unfold nextDifferential
  rw [biprod.inr_desc]
  change (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app _
    ((evaluateY φ n).app _ (generator φ n a)) = _
  rw [evaluateY_generator]

end PresheafOfModules.RepresentedCell
