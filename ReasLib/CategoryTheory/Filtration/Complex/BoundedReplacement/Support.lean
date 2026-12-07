module

public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated-Graded Support under Filtered Quasi-Isomorphisms

This file isolates the support transport used by filtered truncation and replacement arguments.
The API is symmetric: a filtered quasi-isomorphism identifies homology vanishing and both
cohomological support bounds on its associated graded complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Gr

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Lower cohomological support of the associated graded complex is equivalent to vanishing of
its homology below the cutoff. -/
@[stacks 05S5 "associated-graded cohomological support"]
theorem isGE_iff (K : FilteredComplex A) (a : ℤ) :
    K.associatedGraded.IsGE a ↔
      ∀ n : ℤ, n < a → IsZero (K.associatedGraded.homology n) := by
  simp only [CochainComplex.isGE_iff, HomologicalComplex.exactAt_iff_isZero_homology]

/-- Upper cohomological support of the associated graded complex is equivalent to vanishing of
its homology above the cutoff. -/
@[stacks 05S5 "associated-graded cohomological support"]
theorem isLE_iff (K : FilteredComplex A) (b : ℤ) :
    K.associatedGraded.IsLE b ↔
      ∀ n : ℤ, b < n → IsZero (K.associatedGraded.homology n) := by
  simp only [CochainComplex.isLE_iff, HomologicalComplex.exactAt_iff_isZero_homology]

namespace QuasiIso

/-- Filtered quasi-isomorphisms are closed under composition. -/
@[stacks 05S5 "filtered quasi-isomorphism composition"]
theorem comp {K L M : FilteredComplex A} (f : K ⟶ L) (g : L ⟶ M)
    (hf : _root_.QuasiIso (associatedGradedMap f))
    (hg : _root_.QuasiIso (associatedGradedMap g)) :
    _root_.QuasiIso (associatedGradedMap (f ≫ g)) := by
  letI := hf
  letI := hg
  change _root_.QuasiIso (associatedGradedFunctor.map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

/-- If a composite and its left factor are filtered quasi-isomorphisms, then its right
factor is a filtered quasi-isomorphism. -/
@[stacks 05S5 "filtered quasi-isomorphism cancellation"]
theorem of_comp_left {K L M : FilteredComplex A} (f : K ⟶ L) (g : L ⟶ M)
    (hf : _root_.QuasiIso (associatedGradedMap f))
    (hfg : _root_.QuasiIso (associatedGradedMap (f ≫ g))) :
    _root_.QuasiIso (associatedGradedMap g) := by
  letI := hf
  haveI : _root_.QuasiIso (associatedGradedMap f ≫ associatedGradedMap g) := by
    change _root_.QuasiIso (associatedGradedFunctor.map f ≫ associatedGradedFunctor.map g)
    rw [← Functor.map_comp]
    exact hfg
  exact _root_.quasiIso_of_comp_left (associatedGradedMap f) (associatedGradedMap g)

/-- If a composite and its right factor are filtered quasi-isomorphisms, then its left
factor is a filtered quasi-isomorphism. -/
@[stacks 05S5 "filtered quasi-isomorphism cancellation"]
theorem of_comp_right {K L M : FilteredComplex A} (f : K ⟶ L) (g : L ⟶ M)
    (hg : _root_.QuasiIso (associatedGradedMap g))
    (hfg : _root_.QuasiIso (associatedGradedMap (f ≫ g))) :
    _root_.QuasiIso (associatedGradedMap f) := by
  letI := hg
  haveI : _root_.QuasiIso (associatedGradedMap f ≫ associatedGradedMap g) := by
    change _root_.QuasiIso (associatedGradedFunctor.map f ≫ associatedGradedFunctor.map g)
    rw [← Functor.map_comp]
    exact hfg
  exact _root_.quasiIso_of_comp_right (associatedGradedMap f) (associatedGradedMap g)

/-- A filtered quasi-isomorphism preserves and reflects vanishing of associated-graded homology
in each degree. -/
@[stacks 05S5 "filtered quasi-isomorphism support"]
theorem homology_isZero_iff {K L : FilteredComplex A} (f : K ⟶ L)
    (hf : _root_.QuasiIso (associatedGradedMap f)) (n : ℤ) :
    IsZero (K.associatedGraded.homology n) ↔ IsZero (L.associatedGraded.homology n) := by
  letI := hf
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology]
  exact _root_.exactAt_iff_of_quasiIsoAt (associatedGradedMap f) n

/-- A filtered quasi-isomorphism preserves and reflects lower cohomological support of the
associated graded complex. -/
@[stacks 05S5 "filtered quasi-isomorphism support"]
theorem isGE_iff {K L : FilteredComplex A} (f : K ⟶ L)
    (hf : _root_.QuasiIso (associatedGradedMap f)) (a : ℤ) :
    K.associatedGraded.IsGE a ↔ L.associatedGraded.IsGE a := by
  rw [Gr.isGE_iff K a, Gr.isGE_iff L a]
  exact forall_congr' (fun n => forall_congr' (fun _ => homology_isZero_iff f hf n))

/-- A filtered quasi-isomorphism preserves and reflects upper cohomological support of the
associated graded complex. -/
@[stacks 05S5 "filtered quasi-isomorphism support"]
theorem isLE_iff {K L : FilteredComplex A} (f : K ⟶ L)
    (hf : _root_.QuasiIso (associatedGradedMap f)) (b : ℤ) :
    K.associatedGraded.IsLE b ↔ L.associatedGraded.IsLE b := by
  rw [Gr.isLE_iff K b, Gr.isLE_iff L b]
  exact forall_congr' (fun n => forall_congr' (fun _ => homology_isZero_iff f hf n))

end QuasiIso

end CategoryTheory.FilteredComplex.Gr
