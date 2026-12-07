module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.ProductTotal
public import ReasLib.CategoryTheory.Abelian.RightDerived.AcyclicResolution
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso

/-!
# Total Complexes of Coaugmented Coresolutions

@stack 0H0Q
@stack 0EYX
@stack 0E1Q
@stack 09J0

This file specializes the axis-comparison API to a cochain complex of cochain complexes reindexed
along `ComplexShape.embeddingUpNat`. Both coproduct and product totalizations use the same
zeroth-column map, so the coaugmentation relation is stated once and reused by both constructions.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂.CoaugmentedResolution

section ComparisonMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The cohomological double complex obtained by extending the outer degree of a cochain complex
of cochain complexes from `ℕ` to `ℤ`. -/
@[stacks 0E1Q, stacks 09J0 "reindexed coaugmented coresolution"]
abbrev bicomplex (A : CochainComplex (CochainComplex C ℤ) ℕ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.extend embeddingUpNat

/-- Reindexing a cochain complex of cochain complexes from outer degree `ℕ` to the
cohomological double-complex grading `ℤ`. -/
@[stacks 0E1Q, stacks 09J0 "functorial reindexing of a coaugmented coresolution"]
abbrev bicomplexFunctor :
    CochainComplex (CochainComplex C ℤ) ℕ ⥤ HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  embeddingUpNat.extendFunctor (CochainComplex C ℤ)

/-- The map of reindexed double complexes induced by a map of cochain complexes of cochain
complexes. -/
@[stacks 0E1Q, stacks 09J0 "map of reindexed coaugmented coresolutions"]
abbrev bicomplexMap {A B : CochainComplex (CochainComplex C ℤ) ℕ} (f : A ⟶ B) :
    bicomplex A ⟶ bicomplex B :=
  bicomplexFunctor.map f

/-- The canonical identification between the zeroth column of the reindexed coresolution and its
original degree-zero cochain complex. -/
@[stacks 0E1Q, stacks 09J0 "coaugmented zeroth-column identification"]
noncomputable abbrev zeroColumnIso
    (A : CochainComplex (CochainComplex C ℤ) ℕ) :
    (bicomplex A).X 0 ≅ A.X 0 :=
  A.extendXIso embeddingUpNat rfl

/-- The map into the zeroth column of the reindexed coresolution induced by a coaugmentation
`M ⟶ A.X 0`. -/
@[stacks 0E1Q, stacks 09J0 "coaugmentation zeroth-column map"]
noncomputable abbrev zeroColumnMap
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) :
    M ⟶ (bicomplex A).X 0 :=
  coaugmentation ≫ (zeroColumnIso A).inv

/-- The coaugmentation relation says exactly that the zeroth-column map is killed by the outgoing
horizontal differential of the reindexed coresolution. -/
@[stacks 0E1Q, stacks 09J0 "coaugmentation zeroth-column cycle condition"]
theorem zeroColumnMap_comp_d
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0) :
    zeroColumnMap A coaugmentation ≫ (bicomplex A).d 0 1 = 0 := by
  dsimp [zeroColumnMap, bicomplex]
  rw [HomologicalComplex.extend_d_eq (K := A) (e := embeddingUpNat)
    (i := 0) (j := 1) (by simp) (by simp)]
  simp only [zeroColumnIso, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [← Category.assoc, h_coaugmentation, zero_comp]

/-- The short complex consisting of a coaugmentation and the first differential of its
coresolution. -/
@[stacks 0E1Q "the initial short complex of a coaugmented coresolution"]
abbrev shortComplex
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0) :
    ShortComplex (CochainComplex C ℤ) :=
  { X₁ := M
    X₂ := A.X 0
    X₃ := A.X 1
    f := coaugmentation
    g := A.d 0 1
    zero := h_coaugmentation }

namespace ToTotal

/-- The canonical map from a coaugmentation target into the coproduct total of its reindexed
coresolution. -/
@[stacks 0E1Q "the coaugmentation-to-total comparison"]
noncomputable def map [HasCountableCoproducts C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0) :
    M ⟶ HomologicalComplex₂.total (bicomplex A) (up ℤ) :=
  ZeroColumn.ToTotal.map (zeroColumnMap A coaugmentation)
    ((ZeroColumn.comp_d_eq_zero_iff (A := bicomplex A)
      (zeroColumnMap A coaugmentation)).mp
      (zeroColumnMap_comp_d A coaugmentation h_coaugmentation))

/-- The coproduct-total comparison is independent of the proof of the coaugmentation relation. -/
theorem map_proof_irrel [HasCountableCoproducts C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0)
    (h h' : coaugmentation ≫ A.d 0 1 = 0) :
    map A coaugmentation h = map A coaugmentation h' := by
  rfl

end ToTotal

namespace ToProductTotal

/-- The canonical map from a coaugmentation target into the product total of its reindexed
coresolution. -/
@[stacks 09J0 "the coaugmentation-to-product-total comparison"]
noncomputable def map [HasCountableProducts C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0) :
    M ⟶ ProductTotal.complex (bicomplex A) :=
  ProductTotal.ZeroColumn.ToTotal.map (zeroColumnMap A coaugmentation)
    (zeroColumnMap_comp_d A coaugmentation h_coaugmentation)

/-- The product-total comparison is independent of the proof of the coaugmentation relation. -/
theorem map_proof_irrel [HasCountableProducts C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0)
    (h h' : coaugmentation ≫ A.d 0 1 = 0) :
    map A coaugmentation h = map A coaugmentation h' := by
  rfl

end ToProductTotal

end ComparisonMaps

section Opcycles

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- The shifted rowwise cokernel complex associated to a cochain complex of cochain complexes. -/
@[stacks 09J0 "shifted rowwise cokernel complex"]
abbrev opcycles (A : CochainComplex (CochainComplex C ℤ) ℕ) (q : ℤ) :
    CochainComplex C ℕ :=
  ((opcyclesFunctor C (up ℤ) (q + 1)).mapHomologicalComplex (up ℕ)).obj A

/-- Applying shifted opcycles to a coaugmentation relation gives the zero composite needed for
the coaugmented row of cokernels. -/
theorem opcyclesMap_comp_d
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0)
    (q : ℤ) :
    opcyclesMap coaugmentation (q + 1) ≫ (opcycles A q).d 0 1 = 0 := by
  change opcyclesMap coaugmentation (q + 1) ≫ opcyclesMap (A.d 0 1) (q + 1) = 0
  rw [← opcyclesMap_comp, h_coaugmentation, opcyclesMap_zero]

/-- The coaugmented short complex on the shifted rowwise cokernels in vertical degree `q`. -/
@[stacks 09J0 "coaugmented short complex on shifted rowwise cokernels"]
noncomputable abbrev opcyclesShortComplex
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0)
    (q : ℤ) : ShortComplex C :=
  ShortComplex.mk (opcyclesMap coaugmentation (q + 1)) ((opcycles A q).d 0 1)
    (opcyclesMap_comp_d A coaugmentation h_coaugmentation q)

end Opcycles

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The initial two cokernel-row hypotheses identify the cokernel of the source with
zeroth horizontal homology of the shifted cokernel row. This is a statement about the
cokernel row, not a convergence assertion for the unbounded product total. -/
theorem isIso_opcycles_homology_zero
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0)
    (q : ℤ) [h_mono : Mono (opcyclesMap coaugmentation (q + 1))]
    (h_exact_zero : (opcyclesShortComplex A coaugmentation h_coaugmentation q).Exact) :
    IsIso ((opcycles A q).liftCycles (opcyclesMap coaugmentation (q + 1)) 1
      (by simp) (opcyclesMap_comp_d A coaugmentation h_coaugmentation q) ≫
        (opcycles A q).homologyπ 0) := by
  haveI : IsIso ((opcycles A q).liftCycles (opcyclesMap coaugmentation (q + 1)) 1
      (by simp) (opcyclesMap_comp_d A coaugmentation h_coaugmentation q)) := by
    rw [CochainComplex.isIso_liftCycles_iff]
    exact ⟨h_exact_zero, h_mono⟩
  infer_instance

/-- The horizontal row of vertical homology objects, in every integer vertical degree. -/
abbrev homologyRow (A : CochainComplex (CochainComplex C ℤ) ℕ) (q : ℤ) :
    CochainComplex C ℕ :=
  ((homologyFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A

set_option backward.isDefEq.respectTransparency false in
/-- Projection of an evaluated row onto its row of vertical opcycles. -/
noncomputable def rowToOpcycles
    (A : CochainComplex (CochainComplex C ℤ) ℕ) (q : ℤ) :
    ((eval C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A ⟶
      ((opcyclesFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A where
  f n := (A.X n).pOpcycles q
  comm' i j _ := p_opcyclesMap (A.d i j) q

set_option backward.isDefEq.respectTransparency false in
/-- The vertical differential descends from opcycles, naturally in the horizontal degree. -/
noncomputable def rowFromOpcycles
    (A : CochainComplex (CochainComplex C ℤ) ℕ) (q : ℤ) :
    ((opcyclesFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A ⟶
      ((eval C (up ℤ) (q + 1)).mapHomologicalComplex (up ℕ)).obj A where
  f n := (A.X n).fromOpcycles q (q + 1)
  comm' i j _ := by
    change (A.X i).fromOpcycles q (q + 1) ≫ (A.d i j).f (q + 1) =
      opcyclesMap (A.d i j) q ≫ (A.X j).fromOpcycles q (q + 1)
    rw [← cancel_epi ((A.X i).pOpcycles q)]
    simp only [p_fromOpcycles_assoc, p_opcyclesMap_assoc, Category.assoc, p_fromOpcycles]
    exact ((A.d i j).comm q (q + 1)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Exact horizontal rows of objects and opcycles imply exact horizontal rows of homology.
The proof uses two short exact sequences of horizontal complexes, splitting the canonical
four-term sequence `0 → Hᵠ → Qᵠ → Xᵠ⁺¹ → Qᵠ⁺¹ → 0` at its image. Thus it works in any
abelian category, with no elementwise lifting or assumptions on infinite products. -/
theorem acyclic_homologyRow_of_acyclic_opcycles
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (h_rows : ∀ q : ℤ,
      (((eval C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A).Acyclic)
    (h_opcycles : ∀ q : ℤ,
      (((opcyclesFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A).Acyclic)
    (q : ℤ) : (homologyRow A q).Acyclic := by
  let Q := ((opcyclesFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A
  let E := ((eval C (up ℤ) (q + 1)).mapHomologicalComplex (up ℕ)).obj A
  let Q' := ((opcyclesFunctor C (up ℤ) (q + 1)).mapHomologicalComplex (up ℕ)).obj A
  let F : Q ⟶ E := rowFromOpcycles A q
  let P : E ⟶ Q' := rowToOpcycles A (q + 1)
  have hFP : F ≫ P = 0 := by
    ext n
    dsimp [F, P, rowFromOpcycles, rowToOpcycles]
    rw [← cancel_epi ((A.X n).pOpcycles q)]
    simp
  let S := ShortComplex.mk F P hFP
  have hS : S.Exact := by
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    let T := ShortComplex.mk ((A.X n).d q (q + 1)) ((A.X n).pOpcycles (q + 1))
      ((A.X n).d_pOpcycles q (q + 1))
    have hT : T.Exact := T.exact_of_g_is_cokernel
      ((A.X n).opcyclesIsCokernel q (q + 1) (by simp))
    let φ : T ⟶ S.map (eval C (up ℕ) n) :=
      { τ₁ := (A.X n).pOpcycles q
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by
          change (A.X n).pOpcycles q ≫ (A.X n).fromOpcycles q (q + 1) =
            (A.X n).d q (q + 1) ≫ 𝟙 _
          simp
        comm₂₃ := by
          change 𝟙 _ ≫ (A.X n).pOpcycles (q + 1) = (A.X n).pOpcycles (q + 1) ≫ 𝟙 _
          simp }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hT
  let T := ShortComplex.mk S.iCycles P S.iCycles_g
  have hT : T.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance ?_
    · exact T.exact_of_f_is_kernel S.cyclesIsKernel
    · exact HomologicalComplex.epi_of_epi_f P (fun n => by
        dsimp [P, rowToOpcycles]
        infer_instance)
  let I : homologyRow A q ⟶ Q :=
    ((natTransHomologyι C (up ℤ) q).mapHomologicalComplex (up ℕ)).app A
  have hIF : I ≫ F = 0 := by
    ext n
    exact (A.X n).homologyι_comp_fromOpcycles q (q + 1)
  have hIU : I ≫ S.toCycles = 0 := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, zero_comp]
    exact hIF
  let U := ShortComplex.mk I S.toCycles hIU
  have hU : U.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ hS.epi_toCycles
    · let V := ShortComplex.mk I F hIF
      have hV : V.Exact := by
        apply HomologicalComplex.exact_of_degreewise_exact
        intro n
        exact ShortComplex.exact_of_f_is_kernel _
          ((A.X n).homologyIsKernel q (q + 1) (by simp))
      let φ : U ⟶ V :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := S.iCycles
          comm₂₃ := by
            simpa only [U, V, Category.id_comp] using S.toCycles_i.symm }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hV
    · exact HomologicalComplex.mono_of_mono_f I (fun n =>
        inferInstanceAs (Mono ((A.X n).homologyι q)))
  have quasiIso_of_acyclic {K L : CochainComplex C ℕ} (f : K ⟶ L)
      (hK : K.Acyclic) (hL : L.Acyclic) : QuasiIso f := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_exactAt f n (hK n)).mpr (hL n)
  have hB : S.cycles.Acyclic := hT.acyclic_X₁
    (quasiIso_of_acyclic P (h_rows (q + 1)) (h_opcycles (q + 1)))
  exact hU.acyclic_X₁ (quasiIso_of_acyclic S.toCycles (h_opcycles q) hB)

/-- A functor carries the augmented sequence to an acyclic complex if its initial map is
monic and the initial and subsequent short complexes are exact after applying the functor.
No preservation of exactness by the functor itself is required. -/
theorem acyclic_map_augment
    (F : CochainComplex C ℤ ⥤ C) [F.PreservesZeroMorphisms]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (ι : M ⟶ A.X 0) (hι : ι ≫ A.d 0 1 = 0)
    (h_mono : Mono (F.map ι))
    (h_zero : ((shortComplex A ι hι).map F).Exact)
    (h_succ : ∀ n : ℕ, ((F.mapHomologicalComplex (up ℕ)).obj A).ExactAt (n + 1)) :
    ((F.mapHomologicalComplex (up ℕ)).obj (A.augment ι hι)).Acyclic := by
  intro n
  rcases n with (_ | _ | n)
  · rw [exactAt_iff' _ 0 0 1 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_mono _ ?_).mpr h_mono
    simp [HomologicalComplex.sc', CochainComplex.augment]
    rfl
  · rw [exactAt_iff' _ 0 1 2 (by simp) (by simp)]
    exact h_zero
  · rw [exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
    exact (exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mp (h_succ n)

/-- The complete augmented row of vertical homology is acyclic in every integer degree,
under the object-row and shifted-opcycles-row hypotheses of Stacks 09J0. -/
theorem acyclic_augmented_homologyRow_of_exact_opcycles
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (ι : M ⟶ A.X 0) (hι : ι ≫ A.d 0 1 = 0) [Mono ι]
    (h_exact_zero : (shortComplex A ι hι).Exact)
    (h_exact : ∀ n : ℕ, A.ExactAt (n + 1))
    (h_opcycles_mono : ∀ q : ℤ, Mono (opcyclesMap ι (q + 1)))
    (h_opcycles_exact_zero : ∀ q : ℤ, (opcyclesShortComplex A ι hι q).Exact)
    (h_opcycles_exact : ∀ q : ℤ, ∀ n : ℕ, (opcycles A q).ExactAt (n + 1))
    (q : ℤ) : (homologyRow (A.augment ι hι) q).Acyclic := by
  apply acyclic_homologyRow_of_acyclic_opcycles
  · intro r
    apply acyclic_map_augment (eval C (up ℤ) r) A ι hι inferInstance
      (h_exact_zero.map (eval C (up ℤ) r))
    intro n
    change ((A.sc (n + 1)).map (eval C (up ℤ) r)).Exact
    exact (h_exact n).map (eval C (up ℤ) r)
  · intro r
    obtain ⟨s, rfl⟩ : ∃ s : ℤ, s + 1 = r := ⟨r - 1, by omega⟩
    exact acyclic_map_augment (opcyclesFunctor C (up ℤ) (s + 1)) A ι hι
      (h_opcycles_mono s) (h_opcycles_exact_zero s) (h_opcycles_exact s)

/-- All three exactness assertions in the augmented homology row of Stacks 09J0:
the coaugmentation is monic, the row is exact at its zeroth column, and it is exact at
every subsequent column. These hold for every integer vertical degree. -/
theorem exact_homologyRows_of_exact_opcycles
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (ι : M ⟶ A.X 0) (hι : ι ≫ A.d 0 1 = 0) [Mono ι]
    (h_exact_zero : (shortComplex A ι hι).Exact)
    (h_exact : ∀ n : ℕ, A.ExactAt (n + 1))
    (h_opcycles_mono : ∀ q : ℤ, Mono (opcyclesMap ι (q + 1)))
    (h_opcycles_exact_zero : ∀ q : ℤ, (opcyclesShortComplex A ι hι q).Exact)
    (h_opcycles_exact : ∀ q : ℤ, ∀ n : ℕ, (opcycles A q).ExactAt (n + 1)) :
    (∀ q : ℤ, Mono (homologyMap ι q)) ∧
      (∀ q : ℤ, ((shortComplex A ι hι).map (homologyFunctor C (up ℤ) q)).Exact) ∧
      (∀ q : ℤ, ∀ n : ℕ, (homologyRow A q).ExactAt (n + 1)) := by
  have h := acyclic_augmented_homologyRow_of_exact_opcycles A ι hι h_exact_zero h_exact
    h_opcycles_mono h_opcycles_exact_zero h_opcycles_exact
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have h0 := (exactAt_iff' _ 0 0 1 (by simp) (by simp)).mp (h q 0)
    exact (ShortComplex.exact_iff_mono _ (by
      simp [HomologicalComplex.sc', homologyRow, CochainComplex.augment]
      rfl)).mp h0
  · intro q
    exact (exactAt_iff' _ 0 1 2 (by simp) (by simp)).mp (h q 1)
  · intro q n
    rw [exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    exact (exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)).mp (h q (n + 2))

namespace ToTotal

/-- In an abelian category with exact countable coproducts, an exact coaugmented coresolution
computes its source by the coproduct total complex. -/
@[stacks 0E1Q "an exact coaugmented coresolution computes its source by totalization"]
theorem quasiIso_of_exact
    [HasCountableCoproducts C] [CountableAB4 C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0)
    [Mono coaugmentation]
    (h_exact_zero : (shortComplex A coaugmentation h_coaugmentation).Exact)
    (h_exact : ∀ n : ℕ, A.ExactAt (n + 1)) :
    QuasiIso (map A coaugmentation h_coaugmentation) := by
  letI hasTotal_of_countableCoproducts (X : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
      X.HasTotal (up ℤ) := fun _ ↦ inferInstance
  let SN := (HomologicalComplex.single (CochainComplex C ℤ) (up ℕ) 0).obj M
  let φ0 : SN ⟶ A := HomologicalComplex.mkHomFromSingle coaugmentation (fun k hk => by
    have hk1 : k = 1 := by simpa using hk.symm
    subst k
    exact h_coaugmentation)
  let B := HomologicalComplex₂.CoaugmentedResolution.bicomplex A
  let aExt : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ B :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
      HomologicalComplex.extendMap φ0 ComplexShape.embeddingUpNat
  have hrow : ∀ q : ℤ,
      QuasiIso (((eval C (up ℤ) q).mapHomologicalComplex (up ℕ)).map φ0) := by
    intro q
    let E := (eval C (up ℤ) q).mapHomologicalComplex (up ℕ)
    let K := E.obj SN
    let L := E.obj A
    let f := E.map φ0
    have hK : ∀ n : ℕ, K.ExactAt (n + 1) := by
      intro n
      have hK0 : SN.ExactAt (n + 1) :=
        exactAt_single_obj (up ℕ) 0 M (n + 1) (by omega)
      change ((SN.sc (n + 1)).map (eval C (up ℤ) q)).Exact
      exact hK0.map (eval C (up ℤ) q)
    have hL : ∀ n : ℕ, L.ExactAt (n + 1) := by
      intro n
      change ((A.sc (n + 1)).map (eval C (up ℤ) q)).Exact
      exact (HomologicalComplex.exact_iff_degreewise_exact (A.sc (n + 1))).mp
        ((HomologicalComplex.exactAt_iff A (n + 1)).mp (h_exact n)) q
    have h0 : IsIso (HomologicalComplex.homologyMap f 0) := by
      let eK0 : M ≅ SN.X 0 := (singleObjXSelf (up ℕ) 0 M).symm
      let ιK0 : M ⟶ SN.X 0 := eK0.hom
      let ιL0 : M ⟶ A.X 0 := coaugmentation
      letI : Mono ιK0 := by dsimp [ιK0]; infer_instance
      have hBase : (ShortComplex.mk (𝟙 M) (0 : M ⟶ SN.X 1)
          (by simp only [Category.id_comp, comp_zero])).Exact := by
        rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
        letI : Epi (𝟙 M) := inferInstance
        rw [cokernel.π_of_epi]
        simp
      have hKzero : ιK0 ≫ SN.d 0 1 = 0 := by
        dsimp [ιK0, eK0, SN]
        simp
        rfl
      have hKaug : (ShortComplex.mk ιK0 (SN.d 0 1) hKzero).Exact := by
        exact ShortComplex.exact_of_iso
          (ShortComplex.isoMk (Iso.refl _) eK0 (Iso.refl _)
            (by
              change 𝟙 M ≫ eK0.hom = 𝟙 M ≫ eK0.hom
              rfl) (by simpa [hKzero])) hBase
      have hLaug : (HomologicalComplex₂.CoaugmentedResolution.shortComplex A coaugmentation h_coaugmentation).Exact :=
        h_exact_zero
      have hι : ιK0 ≫ φ0.f 0 = ιL0 := by
        dsimp [ιK0, ιL0, φ0, HomologicalComplex.mkHomFromSingle]
        simp [eK0, HomologicalComplex.singleObjXSelf,
          HomologicalComplex.singleObjXIsoOfEq]
        exact Category.id_comp _
      exact CategoryTheory.Functor.isIso_homologyMap_zero_of_exact_augmentations
        (K := SN) (L := A) (eval C (up ℤ) q) ιK0 ιL0
        hKzero h_coaugmentation hKaug hLaug φ0 hι
    exact CategoryTheory.Functor.quasiIso_of_exactAt_succ_of_isIso_homologyMap_zero f hK hL h0
  have hrowExt : ∀ q : ℤ,
      QuasiIso (((HomologicalComplex₂.flipFunctor C (up ℤ) (up ℤ)).map aExt).f q) := by
    intro q
    let e := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)
    let g := HomologicalComplex.extendMap φ0 ComplexShape.embeddingUpNat
    let F := eval C (up ℤ) q
    have hbase : QuasiIso (HomologicalComplex.extendMap
        (((eval C (up ℤ) q).mapHomologicalComplex (up ℕ)).map φ0)
        ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (hrow q)
    letI : QuasiIso (HomologicalComplex.extendMap
        ((F.mapHomologicalComplex (up ℕ)).map φ0) ComplexShape.embeddingUpNat) := hbase
    have hg' : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map g) := by
      exact quasiIso_of_arrow_mk_iso
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex (up ℕ)).map φ0)
          ComplexShape.embeddingUpNat)
        ((F.mapHomologicalComplex (up ℤ)).map g)
        (Arrow.isoMk (F.mapExtendUpNatIso SN) (F.mapExtendUpNatIso A)
          (F.mapExtendUpNatIso_naturality φ0).symm).symm
    have he' : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map e.inv) := by
      letI : IsIso ((F.mapHomologicalComplex (up ℤ)).map e.inv) := by infer_instance
      infer_instance
    have hecomp' : QuasiIso
        ((F.mapHomologicalComplex (up ℤ)).map e.inv ≫
          (F.mapHomologicalComplex (up ℤ)).map g) := by
      infer_instance
    dsimp [aExt, B, e, g, F]
    change QuasiIso (((eval C (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
        HomologicalComplex.extendMap φ0 ComplexShape.embeddingUpNat))
    rw [Functor.map_comp]
    infer_instance
  have hA : ∀ p q : ℤ, p < 0 →
      IsZero ((((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M).X p).X q) := by
    intro p q hp
    exact (eval C (up ℤ) q).map_isZero
      (isZero_single_obj_X (up ℤ) 0 M p (by omega))
  have hB : ∀ p q : ℤ, p < 0 → IsZero ((B.X p).X q) := by
    intro p q hp
    exact (eval C (up ℤ) q).map_isZero
      (HomologicalComplex.isZero_extend_X A ComplexShape.embeddingUpNat p (by
        intro i hi
        have hi' : (i : ℤ) = p := by
          simpa [ComplexShape.embeddingUpNat] using hi
        omega
        ))
  have htotal : QuasiIso (HomologicalComplex₂.total.map aExt (up ℤ)) :=
    HomologicalComplex₂.Total.Map.quasiIso_of_rowwise_outerBoundedBelow 0 hA hB aExt hrowExt
  have hsingle : QuasiIso (HomologicalComplex₂.ZeroColumn.Single.toTotal aExt) := by
    have hcomp :
        (HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso (M := M)).hom ≫
            HomologicalComplex₂.total.map aExt (up ℤ) =
          HomologicalComplex₂.ZeroColumn.Single.toTotal aExt := by
      rw [HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso_hom]
      rw [← HomologicalComplex₂.ZeroColumn.Single.toTotal_comp]
      simp
    rw [← hcomp]
    infer_instance
  let aCan : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ B :=
    HomologicalComplex.mkHomFromSingle
      (HomologicalComplex₂.CoaugmentedResolution.zeroColumnMap A coaugmentation)
      (fun k hk => by
        change HomologicalComplex₂.CoaugmentedResolution.zeroColumnMap A coaugmentation ≫
          (HomologicalComplex₂.CoaugmentedResolution.bicomplex A).d 0 k = 0
        rcases hk with rfl
        exact HomologicalComplex₂.CoaugmentedResolution.zeroColumnMap_comp_d
          A coaugmentation h_coaugmentation)
  have ha : aExt = aCan := by
    dsimp [aExt, aCan, B]
    apply HomologicalComplex.Hom.ext
    funext p
    by_cases hp : p = 0
    · subst p
      simp only [HomologicalComplex.comp_f]
      rw [HomologicalComplex.extendSingleIso_inv_f
        (e := ComplexShape.embeddingUpNat) (X := M) (i := 0) (i' := 0) (by simp),
        HomologicalComplex.extendMap_f (φ := φ0) (e := ComplexShape.embeddingUpNat)
          (i := 0) (i' := 0) (by simp)]
      let h0 : ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) := by simp
      let eSN := SN.extendXIso ComplexShape.embeddingUpNat h0
      have hIso : eSN.inv ≫ eSN.hom = 𝟙 _ := eSN.inv_hom_id
      simp [φ0, SN, Category.assoc,
        HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq,
        HomologicalComplex.mkHomFromSingle,
        HomologicalComplex₂.CoaugmentedResolution.bicomplex,
        HomologicalComplex₂.CoaugmentedResolution.zeroColumnIso]
      change (_ ≫ eSN.inv) ≫ eSN.hom ≫ _ = _
      rw [Category.assoc]
      rw [← Category.assoc eSN.inv eSN.hom, hIso]
      simp
      rfl
    · exact (isZero_single_obj_X (up ℤ) 0 M p hp).eq_of_src _ _
  have hcol : HomologicalComplex₂.ZeroColumn.Single.toColumn aCan =
      HomologicalComplex₂.CoaugmentedResolution.zeroColumnMap A coaugmentation := by
    dsimp [HomologicalComplex₂.ZeroColumn.Single.toColumn, aCan]
    simp [HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq,
      HomologicalComplex.mkHomFromSingle]
  have hmap : HomologicalComplex₂.ZeroColumn.Single.toTotal aCan =
      HomologicalComplex₂.CoaugmentedResolution.ToTotal.map A coaugmentation h_coaugmentation := by
    ext n
    rw [HomologicalComplex₂.ZeroColumn.Single.toTotal_f]
    dsimp [HomologicalComplex₂.CoaugmentedResolution.ToTotal.map]
    rw [HomologicalComplex₂.ZeroColumn.ToTotal.map_f]
    rw [congrArg (fun k ↦ k.f n) hcol]
    dsimp [B]
    rfl
  rw [← hmap, ← ha]
  exact hsingle

end ToTotal

namespace ToProductTotal

/-- In an abelian category with exact countable products, exactness of a coaugmented coresolution
and of all shifted rowwise cokernel complexes makes the canonical map into its product total a
quasi-isomorphism. -/
@[stacks 09J0 "exact coaugmented rows and exact cokernel rows compute a product total"]
theorem quasiIso_of_exact_opcycles
    [HasCountableProducts C] [CountableAB4Star C]
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0)
    [Mono coaugmentation]
    (h_exact_zero : (shortComplex A coaugmentation h_coaugmentation).Exact)
    (h_exact : ∀ n : ℕ, A.ExactAt (n + 1))
    (h_opcycles_mono : ∀ q : ℤ, Mono (opcyclesMap coaugmentation (q + 1)))
    (h_opcycles_exact_zero : ∀ q : ℤ,
      (opcyclesShortComplex A coaugmentation h_coaugmentation q).Exact)
    (h_opcycles_exact : ∀ q : ℤ, ∀ n : ℕ, (opcycles A q).ExactAt (n + 1)) :
    QuasiIso (map A coaugmentation h_coaugmentation) := sorry

end ToProductTotal

namespace ProductTotal

/-- Exact countable products turn diagonal acyclicity of a cochain sequence into
degree-zero acyclicity of its product total. -/
@[stacks 0H0Q "diagonal acyclicity for a product total"]
theorem isZero_homology_zero_of_diagonal
    [HasCountableProducts C] [CountableAB4Star C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (hA : ∀ p : ℕ, IsZero ((A.X p).homology (-(p : ℤ)))) :
    IsZero ((HomologicalComplex₂.ProductTotal.complex (bicomplex A)).homology 0) := sorry

/-- In an abelian category with exact countable products, a columnwise quasi-isomorphism of
cochain sequences induces a quasi-isomorphism on product totals. -/
@[stacks 0EYX "columnwise quasi-isomorphisms induce product-total quasi-isomorphisms"]
theorem map_quasiIso_of_columnwise
    [HasCountableProducts C] [CountableAB4Star C]
    {A B : CochainComplex (CochainComplex C ℤ) ℕ} (f : A ⟶ B)
    (hf : ∀ p : ℕ, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.ProductTotal.functor.map (bicomplexMap f)) := sorry

end ProductTotal

end Abelian

end HomologicalComplex₂.CoaugmentedResolution
