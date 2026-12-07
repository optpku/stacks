module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.BoundedSubcomplex
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Logic.Small.Set

@[expose] public section

/-!
# Bounded quotient models detecting nonzero cohomology

The presentation index below depends only on the category's separator. Images of maps from
that separator into cycles give bounded stalk subcomplexes. Their explicit presentations
identify them with quotients of the separator, forming an actual small set of stalk models. The seed models lie below the uniform strict Brown cutoff constructed in
`BoundedSubcomplex`. Countable factorization of derived morphisms remains a separate construction.
-/

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

universe s w v u

namespace CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckSet

open GrothendieckBoundedSubcomplex

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{s} A]

/-- An explicit presentation index large enough for every detecting seed. -/
abbrev seedIndex : Type (max u v) := Subobject (separator A)

variable [HasDerivedCategory.{w} A]

/-- A stalk quotient code uses the small subobject lattice of the actual separator. -/
noncomputable def seedModelObject (n : ℤ) (R : seedIndex A) : DerivedCategory A :=
  DerivedCategory.Q.obj ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj
    (cokernel R.arrow))

/-- An actual set of stalk quotient models, with no representatives selected from existence. -/
noncomputable def seedObjects : Set (DerivedCategory A) :=
  Set.range (fun c : ℤ × seedIndex A ↦ seedModelObject A c.1 c.2)

theorem seedObjects_small : Small.{s} (seedObjects A) := by
  unfold seedObjects
  infer_instance

/-- Every model has a concrete stalk representative bounded termwise by the separator. -/
theorem seedModelObject_bounded (n : ℤ) (R : seedIndex A) :
    ∃ K : CochainComplex A ℤ,
      (∀ i : ℤ, Subobject.smallCardinal.{s} (K.X i) ≤
        Subobject.smallCardinal.{s} (separator A)) ∧
      DerivedCategory.Q.obj K = seedModelObject A n R := by
  let S := R
  let M := cokernel S.arrow
  let K := (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj M
  refine ⟨K, ?_, rfl⟩
  intro i
  by_cases hi : i = n
  · subst i
    change Subobject.smallCardinal.{s}
      (((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj M).X n) ≤ _
    rw [HomologicalComplex.single_obj_X_self]
    apply Cardinal.lift_le.{max u v}.mp
    simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{s}.mpr (Subobject.cardinalMk_le_of_epi (cokernel.π S.arrow))
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi
    haveI := hz.mono (0 : K.X i ⟶ separator A)
    exact Subobject.smallCardinal_le_of_mono (0 : K.X i ⟶ separator A)

/-- The detecting stalk models all lie strictly below the same Brown cutoff.
Thus the seed family is contained in the strict truncation, including its zero terms. -/
theorem seedModelObject_bounded_lt (n : ℤ) (R : seedIndex A) :
    ∃ K : CochainComplex A ℤ,
      (∀ i : ℤ, Subobject.smallCardinal.{s} (K.X i) < brownBound (separator A)) ∧
      DerivedCategory.Q.obj K = seedModelObject A n R := by
  obtain ⟨K, hK, heq⟩ := seedModelObject_bounded A n R
  exact ⟨K, fun i ↦ (hK i).trans_lt (seed_lt_brownBound (separator A)), heq⟩

/-- The comparison is the cokernel descent of the specified presentation. -/
noncomputable def seedPresentationComparison {M : A} (p : separator A ⟶ M) :
    cokernel (kernelSubobject p).arrow ⟶ M :=
  cokernel.desc _ p (kernelSubobject_arrow_comp p)

/-- The inverse descends the specified cokernel projection through the epimorphism. -/
noncomputable def seedPresentationInverse {M : A} (p : separator A ⟶ M) [Epi p] :
    M ⟶ cokernel (kernelSubobject p).arrow :=
  Abelian.epiDesc p (cokernel.π (kernelSubobject p).arrow) (by
    rw [← kernelSubobject_arrow' p, Category.assoc, cokernel.condition, comp_zero])

/-- Both maps of the presentation isomorphism are explicit descents. -/
noncomputable def seedPresentationIso {M : A} (p : separator A ⟶ M) [Epi p] :
    cokernel (kernelSubobject p).arrow ≅ M where
  hom := seedPresentationComparison A p
  inv := seedPresentationInverse A p
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (kernelSubobject p).arrow)).mp
    dsimp only [seedPresentationComparison, seedPresentationInverse]
    rw [← Category.assoc, cokernel.π_desc, Abelian.comp_epiDesc, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi p).mp
    dsimp only [seedPresentationComparison, seedPresentationInverse]
    rw [← Category.assoc, Abelian.comp_epiDesc, cokernel.π_desc, Category.comp_id]

/-- Nonzero cohomology supplies a nonzero map from the actual small model set.
The seed is an image stalk subcomplex; its map stays nonzero after localization because
its map on homology is nonzero. -/
theorem exists_seedObject_map_of_nonzero_homology (K : CochainComplex A ℤ) (n : ℤ)
    (hn : ¬ IsZero (K.homology n)) :
    ∃ E ∈ seedObjects A, ∃ f : E ⟶ DerivedCategory.Q.obj K, f ≠ 0 := by
  classical
  have hq : K.homologyπ n ≠ 0 := fun h ↦ hn (IsZero.of_epi_eq_zero _ h)
  obtain ⟨f, hf, _⟩ := exists_detecting_seed (isSeparator_separator A) (K.homologyπ n) hq
  let p := factorThruImageSubobject f
  let R : seedIndex A := kernelSubobject p
  let E := seedModelObject A n R
  let e : E ≅ DerivedCategory.Q.obj (seedComplex f) := by
    exact DerivedCategory.Q.mapIso
      ((HomologicalComplex.single A (ComplexShape.up ℤ) n).mapIso
        (seedPresentationIso A p))
  refine ⟨E, ⟨(n, R), rfl⟩, e.hom ≫ DerivedCategory.Q.map (seedInclusion f), ?_⟩
  intro hz
  have hz' : DerivedCategory.Q.map (seedInclusion f) = 0 := by
    apply (cancel_epi e.hom).mp
    simpa using hz
  apply seedInclusion_homologyMap_ne_zero f hf
  let H := HomologicalComplexUpToQuasiIso.homologyFunctor A (ComplexShape.up ℤ) n
  let t := HomologicalComplexUpToQuasiIso.homologyFunctorFactors A (ComplexShape.up ℤ) n
  have ht := t.hom.naturality (seedInclusion f)
  change H.map (DerivedCategory.Q.map (seedInclusion f)) ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (seedInclusion f) n at ht
  have ht0 := t.hom.naturality (0 : seedComplex f ⟶ K)
  change H.map (DerivedCategory.Q.map (0 : seedComplex f ⟶ K)) ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (0 : seedComplex f ⟶ K) n at ht0
  rw [DerivedCategory.Q.map_zero, HomologicalComplex.homologyMap_zero, comp_zero] at ht0
  have hzero : H.map (0 : DerivedCategory.Q.obj (seedComplex f) ⟶
      DerivedCategory.Q.obj K) = 0 := zero_of_comp_mono (t.hom.app K) ht0
  rw [hz', hzero, zero_comp] at ht
  exact zero_of_epi_comp (t.hom.app (seedComplex f)) ht.symm

omit [IsGrothendieckAbelian.{s} A] in
/-- A nonzero derived object has nonzero cohomology in some degree of any representative. -/
theorem exists_nonzero_homology_of_not_isZero (K : CochainComplex A ℤ)
    (hK : ¬ IsZero (DerivedCategory.Q.obj K)) :
    ∃ n : ℤ, ¬ IsZero (K.homology n) := by
  classical
  by_contra! h
  haveI : QuasiIso (0 : K ⟶ K) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap,
      (h n).eq_of_src (HomologicalComplex.homologyMap (0 : K ⟶ K) n) (𝟙 _)]
    infer_instance
  exact hK (IsZero.of_epi_eq_zero (DerivedCategory.Q.map (0 : K ⟶ K))
    (DerivedCategory.Q.map_zero K K))

/-- The explicitly bounded quotient-model set detects every nonzero derived object.
Detection is a theorem, not a field assumed of a family of models. -/
theorem seedObjects_detect (X : DerivedCategory A) (hX : ¬ IsZero X) :
    ∃ E ∈ seedObjects A, ∃ f : E ⟶ X, f ≠ 0 := by
  classical
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have hK : ¬ IsZero (DerivedCategory.Q.obj K) := fun h ↦ hX (h.of_iso e.symm)
  obtain ⟨n, hn⟩ := exists_nonzero_homology_of_not_isZero A K hK
  obtain ⟨E, hE, f, hf⟩ := exists_seedObject_map_of_nonzero_homology A K n hn
  refine ⟨E, hE, f ≫ e.hom, ?_⟩
  intro hz
  apply hf
  apply (cancel_mono e.hom).mp
  simpa using hz

end CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckSet
