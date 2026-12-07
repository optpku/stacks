module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Resolution
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Generation of the derived category of modules by the regular module

Every cochain complex of modules has an exhaustive split filtered model whose
graded pieces are coproducts of shifts of the regular module.  Consequently,
the degree-zero regular module weakly generates the unbounded derived category.

@stack 09PB
-/

noncomputable section

open CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

-- Local instance justification (instance diamond): all degree-zero embeddings and shifts below
-- use Mathlib's standard derived-category presentation.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

/-- The regular `R`-module placed in cohomological degree zero. -/
@[stacks 09PB "degree-zero regular module"]
abbrev ringSingle (R : Type u) [Ring R] : DerivedCategory (ModuleCat R) :=
  ModuleCat.single0 (ModuleCat.of R R)

/-- The comparison between consecutive negative filtration indices. -/
@[stacks 09PB "successive negative filtration indices"]
theorem negSucc_le_neg (i : ℕ) :
    -((i + 1 : ℕ) : ℤ) ≤ -((i : ℕ) : ℤ) := sorry

/-- Remark 15.59.11 (1): every cochain complex admits a quasi-isomorphic exhaustive filtered
model with termwise split successor maps and graded pieces that are coproducts of shifts of
the regular module. -/
@[stacks 09PB "Remark 15.59.11 (1)"]
theorem exists_splitFilteredModel (M : CochainComplex (ModuleCat R) ℤ) :
    ∃ (P : FilteredComplex (ModuleCat.{u} R)) (π : P.underlying ⟶ M),
      QuasiIso π ∧
      IsZero (P.stage (1 : ℤ)) ∧
      (∀ n : ℤ, ((P.X n).filtration).IsExhaustive) ∧
      (∀ i : ℕ, ∀ n : ℤ,
        IsSplitMono ((P.stageComparison (negSucc_le_neg i)).f n)) ∧
      (∀ i : ℕ, ∃ (J : Type u) (shift : J → ℤ),
        Nonempty
          (P.gradedPiece (-((i : ℕ) : ℤ)) ≅
            ∐ fun j : J ↦
              (CochainComplex.singleFunctor (ModuleCat R) (shift j)).obj
                (ModuleCat.of R R))) := sorry

/-- Remark 15.59.11 (2): the filtered model yields the standard homotopy-colimit distinguished
triangle, packaged as a generating-family resolution by coproducts of shifts of `R[0]`. -/
@[stacks 09PB "Remark 15.59.11 (2), homotopy-colimit distinguished triangle"]
theorem ringSingleResolution_nonempty
    [HasCoproducts (DerivedCategory (ModuleCat R))]
    (M : DerivedCategory (ModuleCat R)) :
    Nonempty (GeneratingFamilyResolution (fun _ : Unit ↦ ringSingle R) M) := sorry

/-- Remark 15.59.11 (3): a property of derived modules that is stable under coproducts and
distinguished triangles and holds for every shift of `R[0]` holds for every object. -/
@[stacks 09PB "Remark 15.59.11 (3)"]
theorem allDerivedObjects_of_coproducts_triangles_ringShifts
    (T : ObjectProperty (DerivedCategory (ModuleCat R)))
    [∀ ι : Type u, T.IsClosedUnderColimitsOfShape (Discrete ι)]
    (h₁ : ∀ {Δ : Triangle (DerivedCategory (ModuleCat R))},
      Δ ∈ distTriang _ → T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁)
    (h₂ : ∀ {Δ : Triangle (DerivedCategory (ModuleCat R))},
      Δ ∈ distTriang _ → T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂)
    (h₃ : ∀ {Δ : Triangle (DerivedCategory (ModuleCat R))},
      Δ ∈ distTriang _ → T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃)
    (hR : ∀ k : ℤ, T ((ringSingle R)⟦k⟧)) :
    ∀ M, T M := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of maps from the regular module forces degree-zero cohomology to vanish.
A cycle gives a map from the single-term regular module; its image on cohomology is
precisely the class of that cycle. -/
theorem isZero_homology_zero_of_ringSingle_hom_eq_zero
    (M : DerivedCategory (ModuleCat R))
    (h : ∀ f : ringSingle R ⟶ M, f = 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) 0).obj M) := by
  let K := DerivedCategory.Q.objPreimage M
  let e := DerivedCategory.Q.objObjPreimageIso M
  have hz : ∀ f : (CochainComplex.singleFunctor (ModuleCat R) 0).obj
      (ModuleCat.of R R) ⟶ K, DerivedCategory.Q.map f = 0 := by
    intro f
    have hf := h (DerivedCategory.Q.map f ≫ e.hom)
    simpa [K] using congrArg (fun g ↦ g ≫ e.inv) hf
  have hπ : K.homologyπ 0 = 0 := by
    ext z
    let φ : ModuleCat.of R R ⟶ K.cycles 0 :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z)
    let f := HomologicalComplex.mkHomFromSingle (φ ≫ K.iCycles 0)
      (fun j _ ↦ by simp)
    have hf : HomologicalComplex.homologyMap f 0 = 0 := by
      have hn := DerivedCategory.homologyFunctorFactors_hom_naturality f 0
      rw [hz f, Functor.map_zero, zero_comp] at hn
      exact (cancel_epi
        ((DerivedCategory.homologyFunctorFactors (ModuleCat R) 0).hom.app _)).1
          (by simpa using hn.symm)
    have hc : HomologicalComplex.cyclesMap f 0 =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0
          (ModuleCat.of R R)).hom ≫ φ := by
      apply (cancel_mono (K.iCycles 0)).1
      simp [f, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc]
    have hp := HomologicalComplex.homologyπ_naturality f 0
    rw [hf, comp_zero, hc, Category.assoc] at hp
    have hp' : φ ≫ K.homologyπ 0 = 0 :=
      (cancel_epi (HomologicalComplex.singleObjCyclesSelfIso
        (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).hom).1 (by simpa using hp.symm)
    have he := congrArg (fun g : ModuleCat.of R R ⟶ K.homology 0 ↦ g 1) hp'
    change (K.homologyπ 0).hom ((1 : R) • z) = 0 at he
    simpa using he
  exact ((IsZero.of_epi_eq_zero (K.homologyπ 0) hπ).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) 0).app K)).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat R) 0).mapIso e).symm

/-- The degree-zero regular module is a weak generator of the unbounded derived category. -/
@[stacks 09PB "the regular module is a weak generator"]
theorem ringSingle_isWeakGenerator : IsWeakGenerator (ringSingle R) := by
  classical
  intro M hM
  by_contra! h
  apply hM
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) n).obj M) := by
    exact (isZero_homology_zero_of_ringSingle_hom_eq_zero (M⟦n⟧) (h n)).of_iso
      (((DerivedCategory.homologyFunctor (ModuleCat R) 0).shiftIso n 0 n
        (add_zero n)).app M).symm
  haveI : IsIso (0 : M ⟶ M) := by
    apply (DerivedCategory.isIso_iff (ModuleCat R) _).2
    intro n
    rw [Functor.map_zero, (hz n).eq_of_src (0 : _ ⟶ _) (𝟙 _)]
    infer_instance
  exact IsZero.of_epi_eq_zero (0 : M ⟶ M) rfl

end CategoryTheory.ModuleCat
