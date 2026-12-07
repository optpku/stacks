module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Balance for first-quadrant double complexes and module Tor

The general row/column cokernel comparison is the library owner of Stacks 00M1.
The tensor-resolution specialization compares the two derived Tor functors.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ComplexShape
open CategoryTheory.MonoidalCategory
universe u

namespace ModuleCat.TorBalance
variable {R : Type u} [Ring R]

local notation "moduleSingle[" M "]" =>
  CategoryTheory.Functor.obj (ChainComplex.single₀ (ModuleCat R)) M

/-- The `j`-th row of a first-quadrant double complex, viewed as a chain complex in the horizontal
direction. -/
abbrev rowComplexFunctor (j : ℕ) :
    HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ) ⥤ ChainComplex (ModuleCat R) ℕ :=
  (HomologicalComplex.eval (ModuleCat R) (down ℕ) j).mapHomologicalComplex (down ℕ)

/-- The `j`-th row of a first-quadrant double complex, viewed as a chain complex in the horizontal
direction. -/
abbrev rowComplex
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    ChainComplex (ModuleCat R) ℕ :=
  (rowComplexFunctor j).obj A

/-- The degree-`j` term of the row-cokernel complex `R(A)_•`. -/
abbrev rowCokernelObject
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) : ModuleCat R :=
  cokernel ((A.d 1 0).f j)

/-- The canonical augmentation from the `j`-th row of `A` to the corresponding term of
`R(A)_•`. -/
noncomputable def rowAugmentation
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    rowComplex A j ⟶ moduleSingle[rowCokernelObject A j] :=
  (ChainComplex.toSingle₀Equiv (rowComplex A j) (rowCokernelObject A j)).symm
    ⟨cokernel.π ((A.d 1 0).f j), cokernel.condition _⟩

/-- The differential on the row-cokernel complex `R(A)_•`. -/
noncomputable def rowCokernelDifferential
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    rowCokernelObject A (j + 1) ⟶ rowCokernelObject A j :=
  cokernel.map
    ((A.d 1 0).f (j + 1))
    ((A.d 1 0).f j)
    ((A.X 1).d (j + 1) j)
    ((A.X 0).d (j + 1) j)
    (A.d_comm 1 0 (j + 1) j)

/-- Helper for Chap10 Lemma 10 75 3: the row-cokernel differential is characterized after
the cokernel projection. -/
theorem cokernelπ_rowCokernelDifferential
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    cokernel.π ((A.d 1 0).f (j + 1)) ≫ rowCokernelDifferential A j =
      (A.X 0).d (j + 1) j ≫ cokernel.π ((A.d 1 0).f j) := by
  -- The induced differential was defined by the universal cokernel map.
  simp [rowCokernelDifferential]

-- Proof sketch: compose two induced cokernel maps and use that the vertical differentials in the
-- columns square to zero.
/-- Consecutive differentials in the row-cokernel complex compose to zero. -/
theorem rowCokernelDifferential_sq
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    rowCokernelDifferential A (j + 1) ≫ rowCokernelDifferential A j = 0 := by
  -- It suffices to compare after precomposing with the cokernel projection, which is epi.
  apply (cancel_epi (cokernel.π ((A.d 1 0).f (j + 2)))).1
  -- After this reduction, the statement is just `d ≫ d = 0` in the `0`-th row.
  simp [rowCokernelDifferential, Category.assoc]

/-- The chain complex `R(A)_•` obtained by taking rowwise cokernels of the first horizontal
morphism in a double complex. -/
noncomputable def rowCokernelComplex
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of
    (rowCokernelObject A)
    (rowCokernelDifferential A)
    (rowCokernelDifferential_sq A)

/-- Each row of `A` is a resolution of the corresponding term of `R(A)_•` in the canonical
Chapter `10.71` sense: the row augmentation is a quasi-isomorphism. -/
def RowsResolve (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) : Prop :=
  ∀ j, QuasiIso (rowAugmentation A j)

/-- Each column of `A` is a resolution of the corresponding term of `U(A)_•`. -/
abbrev ColumnsResolve (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) : Prop :=
  RowsResolve A.flip

/-- `ColumnsResolve` is definitionally the row-resolution condition on the flipped bicomplex. -/
@[simp] theorem columnsResolve_iff
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    ColumnsResolve A ↔ RowsResolve A.flip :=
  Iff.rfl

/-- The degree-`i` term of the column-cokernel complex `U(A)_•`. -/
abbrev columnCokernelObject
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (i : ℕ) : ModuleCat R :=
  rowCokernelObject A.flip i

/-- The differential on the column-cokernel complex `U(A)_•`. -/
noncomputable abbrev columnCokernelDifferential
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (i : ℕ) :
    columnCokernelObject A (i + 1) ⟶ columnCokernelObject A i :=
  rowCokernelDifferential A.flip i

/-- The chain complex `U(A)_•` obtained by taking columnwise cokernels of the first vertical
morphism in a double complex. -/
noncomputable abbrev columnCokernelComplex
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    ChainComplex (ModuleCat R) ℕ :=
  rowCokernelComplex A.flip

/-- The induced map on the degree-`j` row-cokernel objects. -/
noncomputable def rowCokernelMapComponent
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) (j : ℕ) :
    rowCokernelObject A j ⟶ rowCokernelObject B j :=
  cokernel.map
    ((A.d 1 0).f j)
    ((B.d 1 0).f j)
    ((f.f 1).f j)
    ((f.f 0).f j)
    ((comm_f f 1 0 j).symm)

/-- Helper for Chap10 Lemma 10 75 3: the row-cokernel map is characterized after the
cokernel projection. -/
theorem cokernelπ_rowCokernelMapComponent
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) (j : ℕ) :
    cokernel.π ((A.d 1 0).f j) ≫ rowCokernelMapComponent f j =
      (f.f 0).f j ≫ cokernel.π ((B.d 1 0).f j) := by
  -- This is the defining computation rule for the induced cokernel map.
  simp [rowCokernelMapComponent]

-- Proof sketch: check the square with the induced cokernel maps in consecutive degrees using
-- commutativity of `f` with the vertical differentials; `ChainComplex.ofHom` extends this to a
-- chain map.
theorem rowCokernelMapComponent_comm
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) (j : ℕ) :
    rowCokernelMapComponent f (j + 1) ≫ rowCokernelDifferential B j =
      rowCokernelDifferential A j ≫ rowCokernelMapComponent f j := by
  -- As above, we compare after precomposing with the source cokernel projection.
  apply (cancel_epi (cokernel.π ((A.d 1 0).f (j + 1)))).1
  -- The induced square on cokernels is defined precisely so that this reduces to
  -- compatibility of `f` with the vertical differentials.
  simp [rowCokernelMapComponent, rowCokernelDifferential, Category.assoc]

/-- The component commutativity law in the differential form expected by `ChainComplex.ofHom`. -/
theorem rowCokernelMapComponent_comm_chain
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) (j : ℕ) :
    rowCokernelMapComponent f (j + 1) ≫ (rowCokernelComplex B).d (j + 1) j =
      (rowCokernelComplex A).d (j + 1) j ≫ rowCokernelMapComponent f j := by
  simpa [rowCokernelComplex] using rowCokernelMapComponent_comm f j

/-- The morphism `R(A)_• ⟶ R(B)_•` induced by a morphism of double complexes. -/
noncomputable def rowCokernelMap
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) :
    rowCokernelComplex A ⟶ rowCokernelComplex B :=
  ChainComplex.ofHom (rowCokernelMapComponent f) (rowCokernelMapComponent_comm_chain f)

/-- The morphism `U(A)_• ⟶ U(B)_•` induced by a morphism of double complexes. -/
noncomputable abbrev columnCokernelMap
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) :
    columnCokernelComplex A ⟶ columnCokernelComplex B :=
  rowCokernelMap ((flipFunctor (ModuleCat R) (down ℕ) (down ℕ)).map f)

/-- The degree-`n` component of the canonical map from the total complex of `A` to the rowwise
cokernel complex `R(A)_•`. -/
noncomputable def totalToRowCokernelComponent
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (n : ℕ) :
    (A.total (down ℕ)).X n ⟶ rowCokernelObject A n :=
  A.totalDesc (fun i j h ↦
    if hi : i = 0 then
      (HomologicalComplex₂.XXIsoOfEq (ModuleCat R) (down ℕ) (down ℕ) A hi
        (by simpa [hi] using h)).hom ≫ cokernel.π ((A.d 1 0).f n)
    else
      0)

/-- Helper for Chap10 Lemma 10 75 3: the row comparison component has the expected value on
each total-complex summand. -/
@[reassoc]
private theorem ιTotal_totalToRowCokernelComponent
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (i j n : ℕ) (h : ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (i, j) = n) :
    A.ιTotal (down ℕ) i j n h ≫ totalToRowCokernelComponent A n =
      if hi : i = 0 then
        (HomologicalComplex₂.XXIsoOfEq (ModuleCat R) (down ℕ) (down ℕ) A hi
          (by simpa [hi] using h)).hom ≫ cokernel.π ((A.d 1 0).f n)
      else
        0 := by
  -- The component was defined by `totalDesc`, so the summand computation is its owner lemma.
  simp [totalToRowCokernelComponent]

/-- Helper for Chap10 Lemma 10 75 3: precomposing a total differential with a total summand
inclusion splits into the horizontal and vertical total differentials. -/
private theorem ιTotal_total_d_comp
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (i j n n' : ℕ)
    (h : ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (i, j) = n)
    {X : ModuleCat R} (g : (A.total (down ℕ)).X n' ⟶ X) :
    A.ιTotal (down ℕ) i j n h ≫ (A.total (down ℕ)).d n n' ≫ g =
      A.ιTotal (down ℕ) i j n h ≫ A.D₁ (down ℕ) n n' ≫ g +
        A.ιTotal (down ℕ) i j n h ≫ A.D₂ (down ℕ) n n' ≫ g := by
  -- The total differential is by definition the sum of `D₁` and `D₂`; reassociate once so
  -- later summand-case proofs can rewrite the two pieces separately.
  rw [A.total_d]
  rw [← Category.assoc]
  conv_lhs =>
    arg 1
    erw [Preadditive.comp_add]
  erw [Preadditive.add_comp]
  erw [← Category.assoc]
  erw [Category.assoc]
  rfl

/-- Helper for Chap10 Lemma 10 75 3: a `down ℕ` differential lowers the degree by one. -/
private theorem downRel_eq_succ {n n' : ℕ} (h : (down ℕ).Rel n n') :
    n = n' + 1 := by
  -- The `down` shape is encoded with the target plus one equal to the source.
  simpa [ComplexShape.down, ComplexShape.down'] using h.symm

/-- Helper for Chap10 Lemma 10 75 3: the vertical differential from horizontal degree `0`
survives as the row-cokernel differential after projecting to `R(A)_•`. -/
private theorem rowD₂_zeroHorizontal_totalToRowCokernelComponent
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (n : ℕ) :
    A.d₂ (down ℕ) 0 (n + 1) n ≫ totalToRowCokernelComponent A n =
      (A.X 0).d (n + 1) n ≫ cokernel.π ((A.d 1 0).f n) := by
  -- Rewrite the source-level vertical differential and then evaluate the row component on the
  -- resulting horizontal-degree-zero summand.
  rw [A.d₂_eq (down ℕ) 0
    (show (down ℕ).Rel (n + 1) n by simp [ComplexShape.down, ComplexShape.down'])
    n
    (show ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (0, n) = n by
      simp [ComplexShape.π])]
  simp only [ε₂_def, ε_zero, one_smul]
  erw [Category.assoc]
  erw [ιTotal_totalToRowCokernelComponent]
  simp only [↓reduceDIte, XXIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]

/-- Helper for Chap10 Lemma 10 75 3: vertical differentials from positive horizontal degree
vanish after the row-cokernel comparison component. -/
private theorem rowD₂_positiveHorizontal_totalToRowCokernelComponent_eq_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    {i j n : ℕ} (hi : i ≠ 0) :
    A.d₂ (down ℕ) i j n ≫ totalToRowCokernelComponent A n = 0 := by
  -- If the vertical step exists and lands in total degree `n`, the component formula kills it
  -- because the horizontal degree remains positive; otherwise the total summand map is zero.
  by_cases hrel : (down ℕ).Rel j ((down ℕ).next j)
  · by_cases hπ :
        ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (i, (down ℕ).next j) = n
    · rw [A.d₂_eq (down ℕ) i hrel n hπ]
      simp only [ε₂_def, ε_down_ℕ]
      erw [Linear.units_smul_comp]
      erw [Category.assoc]
      erw [ιTotal_totalToRowCokernelComponent]
      simp [hi]
    · rw [A.d₂_eq_zero' (down ℕ) i hrel n hπ]
      simp
  · rw [A.d₂_eq_zero (down ℕ) i j n hrel]
    simp

/-- Helper for Chap10 Lemma 10 75 3: the horizontal differential from degree `1` is killed by
the defining cokernel projection in `R(A)_•`. -/
private theorem rowD₁_oneHorizontal_totalToRowCokernelComponent_eq_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (n : ℕ) :
    A.d₁ (down ℕ) 1 n n ≫ totalToRowCokernelComponent A n = 0 := by
  -- Rewrite the horizontal differential to the map defining the cokernel and then apply the
  -- cokernel condition after evaluating the degree-zero row component.
  rw [A.d₁_eq (down ℕ)
    (show (down ℕ).Rel 1 0 by simp [ComplexShape.down, ComplexShape.down'])
    n n
    (show ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (0, n) = n by
      simp [ComplexShape.π])]
  simp only [ε₁_def, one_smul]
  erw [Category.assoc]
  erw [ιTotal_totalToRowCokernelComponent]
  simp only [↓reduceDIte, XXIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact cokernel.condition ((A.d 1 0).f n)

/-- Helper for Chap10 Lemma 10 75 3: horizontal differentials not starting in degree `1`
vanish after the row-cokernel comparison component. -/
private theorem rowD₁_notOneHorizontal_totalToRowCokernelComponent_eq_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    {i j n : ℕ} (hi : i ≠ 1) :
    A.d₁ (down ℕ) i j n ≫ totalToRowCokernelComponent A n = 0 := by
  -- A missing horizontal step gives zero immediately; if the step exists, landing in horizontal
  -- degree `0` would force `i = 1`, so the row component kills all remaining cases.
  by_cases hrel : (down ℕ).Rel i ((down ℕ).next i)
  · by_cases hπ :
        ComplexShape.π (down ℕ) (down ℕ) (down ℕ) ((down ℕ).next i, j) = n
    · have hnext_ne : (down ℕ).next i ≠ 0 := by
        intro hzero
        apply hi
        have hsucc : (down ℕ).next i + 1 = i := by
          simpa [ComplexShape.down, ComplexShape.down'] using hrel
        omega
      rw [A.d₁_eq (down ℕ) hrel j n hπ]
      simp only [ε₁_def, one_smul]
      erw [Category.assoc]
      erw [ιTotal_totalToRowCokernelComponent]
      simp [hnext_ne]
    · rw [A.d₁_eq_zero' (down ℕ) hrel j n hπ]
      simp
  · rw [A.d₁_eq_zero (down ℕ) i j n hrel]
    simp

-- Proof sketch: check the identity after precomposing with each summand inclusion `A_{i,j} →
-- Tot(A)_n`. Only the `(i, j) = (0, n)` and `(1, n')` summands contribute, and the remaining
-- relation is exactly the defining compatibility of `cokernel.map`.
/-- The canonical degreewise maps from the total complex to `R(A)_•` commute with the
differentials. -/
theorem totalToRowCokernel_comm
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (n n' : ℕ) (hnn' : (down ℕ).Rel n n') :
    totalToRowCokernelComponent A n ≫ (rowCokernelComplex A).d n n' =
      (A.total (down ℕ)).d n n' ≫ totalToRowCokernelComponent A n' := by
  -- Compare the two maps after precomposing with each total-complex summand.
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  -- The total degree and the `down` differential relation force the three horizontal cases:
  -- `i = 0`, `i = 1`, and `i ≥ 2`.
  have hn : n = i + j := by
    simpa [ComplexShape.π] using h.symm
  have hrel : n' + 1 = i + j := (downRel_eq_succ hnn').symm.trans hn
  subst n
  rcases i with _ | i
  · have hj : j = n' + 1 := by
      omega
    subst j
    -- In horizontal degree `0`, the `D₁` summand vanishes and the `D₂` summand is exactly the
    -- vertical differential defining the row-cokernel complex.
    rw [← Category.assoc, ιTotal_totalToRowCokernelComponent]
    simp only [↓reduceDIte, XXIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    simp only [rowCokernelComplex, ChainComplex.of_d]
    erw [cokernelπ_rowCokernelDifferential]
    erw [ιTotal_total_d_comp]
    rw [HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    have hd₁ : A.d₁ (down ℕ) 0 (n' + 1) n' ≫ totalToRowCokernelComponent A n' = 0 :=
      @rowD₁_notOneHorizontal_totalToRowCokernelComponent_eq_zero
        R _ A 0 (n' + 1) n' (by omega)
    have hd₂ : A.d₂ (down ℕ) 0 (n' + 1) n' ≫ totalToRowCokernelComponent A n' =
        (A.X 0).d (n' + 1) n' ≫ cokernel.π ((A.d 1 0).f n') :=
      rowD₂_zeroHorizontal_totalToRowCokernelComponent A n'
    calc
      (A.X 0).d (n' + 1) n' ≫ cokernel.π ((A.d 1 0).f n') =
          0 + (A.X 0).d (n' + 1) n' ≫ cokernel.π ((A.d 1 0).f n') := by
        simp
      _ = A.d₁ (down ℕ) 0 (n' + 1) n' ≫ totalToRowCokernelComponent A n' +
          A.d₂ (down ℕ) 0 (n' + 1) n' ≫ totalToRowCokernelComponent A n' := by
        rw [hd₁, hd₂]
  rcases i with _ | i
  · have hj : j = n' := by
      omega
    subst j
    -- In horizontal degree `1`, the left side is zero, and the two total-differential summands
    -- are killed by the cokernel condition and positive-horizontal-degree vanishing.
    rw [← Category.assoc, ιTotal_totalToRowCokernelComponent]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, zero_comp]
    erw [ιTotal_total_d_comp]
    rw [HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    change 0 = A.d₁ (down ℕ) 1 n' n' ≫ totalToRowCokernelComponent A n' +
      A.d₂ (down ℕ) 1 n' n' ≫ totalToRowCokernelComponent A n'
    have hd₁ : A.d₁ (down ℕ) 1 n' n' ≫ totalToRowCokernelComponent A n' = 0 :=
      rowD₁_oneHorizontal_totalToRowCokernelComponent_eq_zero A n'
    have hd₂ : A.d₂ (down ℕ) 1 n' n' ≫ totalToRowCokernelComponent A n' = 0 :=
      @rowD₂_positiveHorizontal_totalToRowCokernelComponent_eq_zero
        R _ A 1 n' n' (by omega)
    simpa [hd₁, hd₂]
  · -- In horizontal degree at least `2`, both total-differential summands stay away from
    -- horizontal degree `0`, so the row component kills them.
    rw [← Category.assoc, ιTotal_totalToRowCokernelComponent]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, zero_comp]
    erw [ιTotal_total_d_comp]
    rw [HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    change 0 = A.d₁ (down ℕ) (i + 1 + 1) j n' ≫ totalToRowCokernelComponent A n' +
      A.d₂ (down ℕ) (i + 1 + 1) j n' ≫ totalToRowCokernelComponent A n'
    have hd₁ :
        A.d₁ (down ℕ) (i + 1 + 1) j n' ≫ totalToRowCokernelComponent A n' = 0 :=
      @rowD₁_notOneHorizontal_totalToRowCokernelComponent_eq_zero
        R _ A (i + 1 + 1) j n' (by omega)
    have hd₂ :
        A.d₂ (down ℕ) (i + 1 + 1) j n' ≫ totalToRowCokernelComponent A n' = 0 :=
      @rowD₂_positiveHorizontal_totalToRowCokernelComponent_eq_zero
        R _ A (i + 1 + 1) j n' (by omega)
    simpa [hd₁, hd₂]

/-- The canonical morphism from the total complex of `A` to the rowwise cokernel complex
`R(A)_•`. -/
noncomputable def totalToRowCokernel
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    A.total (down ℕ) ⟶ rowCokernelComplex A where
  f := totalToRowCokernelComponent A
  comm' := totalToRowCokernel_comm A

set_option backward.isDefEq.respectTransparency false in
/-- Helper for Chap10 Lemma 10 75 3: the row comparison map is natural in the bicomplex. -/
private theorem totalToRowCokernel_naturality
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) :
    HomologicalComplex₂.total.map f (down ℕ) ≫ totalToRowCokernel B =
      totalToRowCokernel A ≫ rowCokernelMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  simp only [HomologicalComplex.comp_f, Category.assoc, totalToRowCokernel,
    HomologicalComplex₂.ιTotal_map_assoc]
  by_cases hi : i = 0
  · subst i
    have hj : j = n := by simpa [ComplexShape.π] using h
    subst j
    erw [ιTotal_totalToRowCokernelComponent]
    erw [ιTotal_totalToRowCokernelComponent_assoc]
    simpa [rowCokernelMap, rowCokernelMapComponent] using
      (cokernelπ_rowCokernelMapComponent f n).symm
  · erw [ιTotal_totalToRowCokernelComponent]
    erw [ιTotal_totalToRowCokernelComponent_assoc]
    simp [hi]

/-- Helper for Chap10 Lemma 10 75 3: the degree-zero row augmentation kills the incoming
horizontal differential. -/
private theorem rowAugmentation_comp_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (j : ℕ) :
    (rowComplex A j).d 1 0 ≫ (rowAugmentation A j).f 0 = 0 := by
  rw [← (rowAugmentation A j).comm 1 0, single_obj_d, comp_zero]

/-- Helper for Chap10 Lemma 10 75 3: row resolutions are exact in every positive horizontal
degree. -/
private theorem rowAugmentation_exactAt_succ
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (j i : ℕ) :
    (rowComplex A j).ExactAt (i + 1) := by
  -- A row augmentation is a quasi-isomorphism, and the target single complex is exact away from
  -- degree zero, so the source row is exact in the matching positive degree.
  have hAt : QuasiIsoAt (rowAugmentation A j) (i + 1) :=
    (quasiIso_iff (rowAugmentation A j)).1 (hrows j) (i + 1)
  exact
    (quasiIsoAt_iff_exactAt' (rowAugmentation A j) (i + 1)
      (ChainComplex.exactAt_succ_single_obj (rowCokernelObject A j) i)).1 hAt

set_option backward.isDefEq.respectTransparency false in
/-- Helper for Chap10 Lemma 10 75 3: row resolutions identify horizontal degree-zero homology
with the row cokernel and make the augmentation epimorphic. -/
private theorem rowAugmentation_exactAndEpi_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (j : ℕ) :
    (ShortComplex.mk ((rowComplex A j).d 1 0) ((rowAugmentation A j).f 0)
      (rowAugmentation_comp_zero A j)).Exact ∧ Epi ((rowAugmentation A j).f 0) := by
  simpa [rowAugmentation, rowComplex, rowComplexFunctor, ShortComplex.cokernelSequence] using
    (show (ShortComplex.cokernelSequence ((A.d 1 0).f j)).Exact ∧
        Epi (cokernel.π ((A.d 1 0).f j)) from
      ⟨ShortComplex.cokernelSequence_exact _, inferInstance⟩)

/-- Helper for Chap10 Lemma 10 75 3: the row-cokernel projection is surjective up to
refinements in horizontal degree `0`. -/
theorem rowCokernelProjection_refinement
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (j : ℕ) {T : ModuleCat R}
    (y : T ⟶ rowCokernelObject A j) :
    ∃ (T' : ModuleCat R) (π : T' ⟶ T) (_ : Epi π)
      (z : T' ⟶ (A.X 0).X j), π ≫ y = z ≫ cokernel.π ((A.d 1 0).f j) := by
  exact surjective_up_to_refinements_of_epi (cokernel.π ((A.d 1 0).f j)) y

/-- Helper for Chap10 Lemma 10 75 3: a degree-zero row cycle killed by the cokernel
projection is a horizontal boundary up to refinements. -/
theorem rowZeroBoundary_refinement
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (j : ℕ) {T : ModuleCat R}
    (z : T ⟶ (A.X 0).X j) (hz : z ≫ cokernel.π ((A.d 1 0).f j) = 0) :
    ∃ (T' : ModuleCat R) (π : T' ⟶ T) (_ : Epi π)
      (w : T' ⟶ (A.X 1).X j), π ≫ z = w ≫ (A.d 1 0).f j := by
  exact (ShortComplex.cokernelSequence_exact ((A.d 1 0).f j)).exact_up_to_refinements z hz

/-- Helper for Chap10 Lemma 10 75 3: every positive horizontal row cycle is a boundary up to
refinements. -/
theorem rowPositiveBoundary_refinement
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (j i : ℕ) {T : ModuleCat R}
    (z : T ⟶ (A.X (i + 1)).X j) (hz : z ≫ (A.d (i + 1) i).f j = 0) :
    ∃ (T' : ModuleCat R) (π : T' ⟶ T) (_ : Epi π)
      (w : T' ⟶ (A.X (i + 2)).X j), π ≫ z = w ≫ (A.d (i + 2) (i + 1)).f j := by
  exact ((rowComplex A j).exactAt_iff_exact_up_to_refinements
    (i + 2) (i + 1) i (by simp) (by simp)).1
      (rowAugmentation_exactAt_succ A hrows j i) z hz


section DegreeZero
set_option backward.isDefEq.respectTransparency false

/-- The sole summand of total degree zero, with inverse given by its canonical inclusion. -/
private def zeroTotalIso
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    (A.total (down ℕ)).X 0 ≅ (A.X 0).X 0 where
  hom := A.totalDesc fun p q h ↦
    (HomologicalComplex₂.XXIsoOfEq (ModuleCat R) (down ℕ) (down ℕ) A
      (by change p + q = 0 at h; omega)
      (by change p + q = 0 at h; omega)).hom
  inv := A.ιTotal (down ℕ) 0 0 0 rfl
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    have hp : p = 0 := by change p + q = 0 at h; omega
    have hq : q = 0 := by change p + q = 0 at h; omega
    subst p; subst q
    simp
  inv_hom_id := by simp

private theorem zeroTotalIso_projection
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    (zeroTotalIso A).hom ≫ cokernel.π ((A.d 1 0).f 0) =
      (totalToRowCokernel A).f 0 := by
  apply (cancel_epi (zeroTotalIso A).inv).1
  simp [zeroTotalIso, totalToRowCokernel, totalToRowCokernelComponent]

@[reassoc] private theorem zeroTotal_horizontal
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    A.ιTotal (down ℕ) 1 0 1 rfl ≫ (A.total (down ℕ)).d 1 0 =
      (A.d 1 0).f 0 ≫ (zeroTotalIso A).inv := by
  rw [A.total_d]
  erw [Preadditive.comp_add]
  rw [ι_D₁, ι_D₂,
    A.d₁_eq (down ℕ) (show (down ℕ).Rel 1 0 from rfl) 0 0 rfl,
    A.d₂_eq_zero (down ℕ) 1 0 0 (by simp)]
  simp [ε₁_def, zeroTotalIso]

@[reassoc] private theorem zeroTotal_vertical
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    A.ιTotal (down ℕ) 0 1 1 rfl ≫ (A.total (down ℕ)).d 1 0 =
      (A.X 0).d 1 0 ≫ (zeroTotalIso A).inv := by
  rw [A.total_d]
  erw [Preadditive.comp_add]
  rw [ι_D₁, ι_D₂,
    A.d₁_eq_zero (down ℕ) 0 1 0 (by simp),
    A.d₂_eq (down ℕ) 0 (show (down ℕ).Rel 1 0 from rfl) 0 rfl]
  simp [ε₂_def, zeroTotalIso]

/-- In degree zero, the canonical row-cokernel augmentation induces an isomorphism
on homology for every first-quadrant bicomplex; no row-resolution hypothesis is needed. -/
theorem totalToRowCokernel_quasiIsoAt_zero
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    QuasiIsoAt (totalToRowCokernel A) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Epi (homologyMap (totalToRowCokernel A) 0) := by
    apply (epi_homologyMap_iff_up_to_refinements _ 1 0 0 (by simp) (by simp)).2
    intro T y hy
    obtain ⟨T', π, hπ, z, hz⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π ((A.d 1 0).f 0)) y
    refine ⟨T', π, hπ, z ≫ (zeroTotalIso A).inv, ?_, 0, ?_⟩
    · simp
    · simpa only [zero_comp, add_zero, ← zeroTotalIso_projection,
        Category.assoc, Iso.inv_hom_id_assoc] using hz
  haveI : Mono (homologyMap (totalToRowCokernel A) 0) := by
    apply (mono_homologyMap_iff_up_to_refinements _ 1 0 0 (by simp) (by simp)).2
    intro T x hx y hxy
    obtain ⟨T₁, π₁, hπ₁, z, hz⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π ((A.d 1 0).f 1)) y
    let r := π₁ ≫ x ≫ (zeroTotalIso A).hom - z ≫ (A.X 0).d 1 0
    have hr : r ≫ cokernel.π ((A.d 1 0).f 0) = 0 := by
      dsimp [r]
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
        zeroTotalIso_projection, hxy, ← Category.assoc, hz]
      change z ≫ cokernel.π ((A.d 1 0).f 1) ≫ rowCokernelDifferential A 0 -
        (z ≫ (A.X 0).d 1 0) ≫ cokernel.π ((A.d 1 0).f 0) = 0
      simp only [cokernelπ_rowCokernelDifferential, Category.assoc, sub_self]
    obtain ⟨T₂, π₂, hπ₂, w, hw⟩ :=
      (ShortComplex.cokernelSequence_exact ((A.d 1 0).f 0)).exact_up_to_refinements r hr
    change π₂ ≫ r = w ≫ (A.d 1 0).f 0 at hw
    letI := hπ₁
    letI := hπ₂
    refine ⟨T₂, π₂ ≫ π₁, inferInstance,
      w ≫ A.ιTotal (down ℕ) 1 0 1 rfl +
        π₂ ≫ z ≫ A.ιTotal (down ℕ) 0 1 1 rfl, ?_⟩
    apply (cancel_mono (zeroTotalIso A).hom).1
    simp only [Preadditive.add_comp, Category.assoc,
      zeroTotal_horizontal_assoc, zeroTotal_vertical_assoc, Iso.inv_hom_id, Category.comp_id]
    have hw' : π₂ ≫ π₁ ≫ x ≫ (zeroTotalIso A).hom -
        π₂ ≫ z ≫ (A.X 0).d 1 0 = w ≫ (A.d 1 0).f 0 := by
      simpa only [r, Preadditive.comp_sub, Category.assoc] using hw
    exact (sub_eq_iff_eq_add).1 hw'
  exact isIso_of_mono_of_epi _

end DegreeZero

/-- Rows resolving the cokernel complex make the canonical total augmentation a quasi-isomorphism. -/
theorem totalToRowCokernel_quasiIso
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) :
    QuasiIso (totalToRowCokernel A) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit Koszul signs for the row/column flip. Keeping their proofs local avoids
using the unfinished sign lemmas of the general chain-complex monoidal structure. -/
@[implicit_reducible]
def cokernelTotalSymmetry :
    TotalComplexShapeSymmetry (down ℕ) (down ℕ) (down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p p' h q
    have hp : p = p' + 1 := h.symm
    subst p
    simp only [ε₁_def, ε₂_def, ε_down_ℕ, mul_one]
    rw [Nat.add_mul, one_mul, pow_add, mul_comm]
  σ_ε₂ := by
    rintro p q q' h
    have hq : q = q' + 1 := h.symm
    subst q
    simp only [ε₁_def, ε₂_def, ε_down_ℕ, one_mul]
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_assoc, Int.units_mul_self, mul_one]

attribute [local instance 2000] cokernelTotalSymmetry

/-- The degree-`n` component of the canonical map from the total complex of `A` to its
column-cokernel complex, obtained by flipping `A` and using the row comparison. -/
noncomputable def totalToColumnCokernelComponent
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) (n : ℕ) :
    (A.total (down ℕ)).X n ⟶ columnCokernelObject A n :=
  (A.totalFlipIso (down ℕ)).inv.f n ≫ totalToRowCokernelComponent A.flip n

/-- The components of `totalToColumnCokernel` commute with the differentials. -/
theorem totalToColumnCokernel_comm
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (n n' : ℕ) (_hnn' : (down ℕ).Rel n n') :
    totalToColumnCokernelComponent A n ≫ (columnCokernelComplex A).d n n' =
      (A.total (down ℕ)).d n n' ≫ totalToColumnCokernelComponent A n' := by
  exact ((A.totalFlipIso (down ℕ)).inv ≫ totalToRowCokernel A.flip).comm n n' 

/-- The canonical chain map from the total complex of `A` to its column-cokernel complex. -/
noncomputable def totalToColumnCokernel
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    A.total (down ℕ) ⟶ columnCokernelComplex A where
  f := totalToColumnCokernelComponent A
  comm' := totalToColumnCokernel_comm A

/-- The column comparison is the row comparison for the flipped bicomplex, precomposed with
total-complex symmetry. -/
theorem totalToColumnCokernel_eq_flip
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)) :
    totalToColumnCokernel A =
      (A.totalFlipIso (down ℕ)).inv ≫ totalToRowCokernel A.flip := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Flipping totalization commutes with a morphism of double complexes. -/
private theorem totalFlipIso_inv_naturality
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) :
    HomologicalComplex₂.total.map f (down ℕ) ≫ (B.totalFlipIso (down ℕ)).inv =
      (A.totalFlipIso (down ℕ)).inv ≫
        HomologicalComplex₂.total.map
          ((flipFunctor (ModuleCat R) (down ℕ) (down ℕ)).map f) (down ℕ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, Category.assoc]
  erw [HomologicalComplex₂.ιTotal_map_assoc, ιTotal_totalFlipIso_f_inv,
    ιTotal_totalFlipIso_f_inv_assoc, Linear.units_smul_comp,
    HomologicalComplex₂.ιTotal_map]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The column augmentation is natural in the double complex. -/
private theorem totalToColumnCokernel_naturality
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)} (f : A ⟶ B) :
    HomologicalComplex₂.total.map f (down ℕ) ≫ totalToColumnCokernel B =
      totalToColumnCokernel A ≫ columnCokernelMap f := by
  have hrow :
      HomologicalComplex₂.total.map
          ((flipFunctor (ModuleCat R) (down ℕ) (down ℕ)).map f) (down ℕ) ≫
          totalToRowCokernel B.flip =
        totalToRowCokernel A.flip ≫ columnCokernelMap f :=
    totalToRowCokernel_naturality (A := A.flip) (B := B.flip)
      ((flipFunctor (ModuleCat R) (down ℕ) (down ℕ)).map f)
  calc
    HomologicalComplex₂.total.map f (down ℕ) ≫ totalToColumnCokernel B =
        (HomologicalComplex₂.total.map f (down ℕ) ≫ (B.totalFlipIso (down ℕ)).inv) ≫
          totalToRowCokernel B.flip := by
            rw [totalToColumnCokernel_eq_flip, Category.assoc]
    _ = ((A.totalFlipIso (down ℕ)).inv ≫
          HomologicalComplex₂.total.map
            ((flipFunctor (ModuleCat R) (down ℕ) (down ℕ)).map f) (down ℕ)) ≫
          totalToRowCokernel B.flip := by
            rw [totalFlipIso_inv_naturality]
    _ = (A.totalFlipIso (down ℕ)).inv ≫
          (totalToRowCokernel A.flip ≫ columnCokernelMap f) := by
            simpa only [Category.assoc] using
              congrArg (fun g ↦ (A.totalFlipIso (down ℕ)).inv ≫ g) hrow
    _ = totalToColumnCokernel A ≫ columnCokernelMap f := by
      rw [totalToColumnCokernel_eq_flip, Category.assoc]

/-- If the columns of `A` resolve its column-cokernel complex, the canonical total-complex
comparison is a quasi-isomorphism. -/
theorem totalToColumnCokernel_quasiIso
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hcols : ColumnsResolve A) :
    QuasiIso (totalToColumnCokernel A) := by
  rw [totalToColumnCokernel_eq_flip]
  letI : QuasiIso (totalToRowCokernel A.flip) := totalToRowCokernel_quasiIso A.flip hcols
  infer_instance

/-- Lemma 10.75.3 (1): if every row of `A` resolves the corresponding term of
`rowCokernelComplex A` and every column resolves the corresponding term of
`columnCokernelComplex A`, their homology groups are canonically isomorphic. -/
noncomputable def resolved_double_complex_homology_comparison
    (A : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ))
    (hrows : RowsResolve A) (hcols : ColumnsResolve A) (i : ℕ) :
    (rowCokernelComplex A).homology i ≅ (columnCokernelComplex A).homology i :=
  letI : QuasiIso (totalToRowCokernel A) := totalToRowCokernel_quasiIso A hrows
  letI : QuasiIso (totalToColumnCokernel A) := totalToColumnCokernel_quasiIso A hcols
  (isoOfQuasiIsoAt (totalToRowCokernel A) i).symm ≪≫
    isoOfQuasiIsoAt (totalToColumnCokernel A) i

/-- Lemma 10.75.3 (2): the canonical homology comparison is functorial in morphisms of double
complexes whose rows and columns satisfy the resolution hypotheses. -/
theorem resolved_double_complex_homology_comparison_naturality
    {A B : HomologicalComplex₂ (ModuleCat R) (down ℕ) (down ℕ)}
    (hrowsA : RowsResolve A) (hcolsA : ColumnsResolve A)
    (hrowsB : RowsResolve B) (hcolsB : ColumnsResolve B)
    (f : A ⟶ B) (i : ℕ) :
    homologyMap (rowCokernelMap f) i ≫
        (resolved_double_complex_homology_comparison B hrowsB hcolsB i).hom =
      (resolved_double_complex_homology_comparison A hrowsA hcolsA i).hom ≫
        homologyMap (columnCokernelMap f) i := by
  letI : QuasiIso (totalToRowCokernel A) := totalToRowCokernel_quasiIso A hrowsA
  letI : QuasiIso (totalToRowCokernel B) := totalToRowCokernel_quasiIso B hrowsB
  letI : QuasiIso (totalToColumnCokernel A) := totalToColumnCokernel_quasiIso A hcolsA
  letI : QuasiIso (totalToColumnCokernel B) := totalToColumnCokernel_quasiIso B hcolsB
  have hrow := congrArg (fun g ↦ homologyMap g i) (totalToRowCokernel_naturality f)
  have hcol := congrArg (fun g ↦ homologyMap g i) (totalToColumnCokernel_naturality f)
  simp only [homologyMap_comp] at hrow hcol
  apply (cancel_epi (homologyMap (totalToRowCokernel A) i)).1
  simp only [resolved_double_complex_homology_comparison, Iso.trans_hom, Iso.symm_hom,
    isoOfQuasiIsoAt_hom]
  rw [← Category.assoc (homologyMap (totalToRowCokernel A) i)
    (homologyMap (rowCokernelMap f) i), ← hrow]
  simpa only [Category.assoc, isoOfQuasiIsoAt_hom_inv_id_assoc] using hcol


end ModuleCat.TorBalance

namespace ModuleCat.TorBalance
section TensorSingle
variable {R : Type u} [CommRing R]
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
/-- The complex concentrated in degree zero, used in the tensor collapse maps. -/
abbrev singleComplex (M : ModuleCat.{u} R) := (ChainComplex.single₀ (ModuleCat R)).obj M

/-- Collapse onto the horizontal-degree-zero summand, with zero on all other summands. -/
def singleTensorCollapse (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    (HomologicalComplex.tensorObj (singleComplex M) K).X n ⟶ M ⊗ K.X n :=
  mapBifunctorDesc (fun p q h ↦ if hp : p = 0 then by
    subst p
    have hq : q = n := by simpa [ComplexShape.π] using h
    subst q
    exact (singleObjXSelf (down ℕ) 0 M).hom ▷ K.X n
  else 0)

/-- Include the surviving summand of the tensor with a single complex on the left. -/
def singleTensorInclusion (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    M ⊗ K.X n ⟶ (HomologicalComplex.tensorObj (singleComplex M) K).X n :=
  (singleObjXSelf (down ℕ) 0 M).inv ▷ K.X n ≫
    ιTensorObj (singleComplex M) K 0 n n (zero_add n)

lemma singleTensorInclusion_collapse (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    singleTensorInclusion M K n ≫ singleTensorCollapse M K n = 𝟙 _ := by
  simp [singleTensorInclusion, singleTensorCollapse, singleComplex, ιTensorObj]

lemma singleTensorCollapse_inclusion (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    singleTensorCollapse M K n ≫ singleTensorInclusion M K n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro p q h
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by simpa [ComplexShape.π] using h
    subst q
    simp [singleTensorCollapse, singleTensorInclusion, singleComplex, ιTensorObj]
  · exact ((tensorRight (K.X q)).map_isZero
      (isZero_single_obj_X (down ℕ) 0 M p hp)).eq_of_src _ _

lemma singleTensorInclusion_comm (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ)
    (i j : ℕ) (hij : (down ℕ).Rel i j) :
    singleTensorInclusion M K i ≫ (HomologicalComplex.tensorObj (singleComplex M) K).d i j =
      (M ◁ K.d i j) ≫ singleTensorInclusion M K j := by
  simp only [singleTensorInclusion, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    ιTensorObj]
  erw [mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  erw [mapBifunctor.d₁_eq_zero _ _ _ _ 0 i j (by simp [ComplexShape.down, ComplexShape.down'])]
  simp only [comp_zero, zero_add]
  erw [mapBifunctor.d₂_eq _ _ _ _ 0 hij j (by simp [ComplexShape.π])]
  dsimp
  simp [ComplexShape.ε₂_def, ComplexShape.ε_zero, Category.assoc]

/-- Tensoring a single complex on the left is termwise tensoring on the left. -/
def singleTensorIso (M : ModuleCat.{u} R) (K : ChainComplex (ModuleCat R) ℕ) :
    HomologicalComplex.tensorObj (singleComplex M) K ≅ ((tensorLeft M).mapHomologicalComplex (down ℕ)).obj K :=
  (Hom.isoOfComponents (fun n ↦
    { hom := singleTensorInclusion M K n
      inv := singleTensorCollapse M K n
      hom_inv_id := singleTensorInclusion_collapse M K n
      inv_hom_id := singleTensorCollapse_inclusion M K n })
    (fun i j h ↦ singleTensorInclusion_comm M K i j h)).symm

/-- Collapse onto the vertical-degree-zero summand, with zero on all other summands. -/
def tensorSingleCollapse (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R) (n : ℕ) :
    (HomologicalComplex.tensorObj K (singleComplex N)).X n ⟶ K.X n ⊗ N :=
  mapBifunctorDesc (fun p q h ↦ if hq : q = 0 then by
    subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    exact K.X n ◁ (singleObjXSelf (down ℕ) 0 N).hom
  else 0)

/-- Include the surviving summand of the tensor with a single complex on the right. -/
def tensorSingleInclusion (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R) (n : ℕ) :
    K.X n ⊗ N ⟶ (HomologicalComplex.tensorObj K (singleComplex N)).X n :=
  K.X n ◁ (singleObjXSelf (down ℕ) 0 N).inv ≫
    ιTensorObj K (singleComplex N) n 0 n (add_zero n)

lemma tensorSingleInclusion_collapse (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R) (n : ℕ) :
    tensorSingleInclusion K N n ≫ tensorSingleCollapse K N n = 𝟙 _ := by
  simp [tensorSingleInclusion, tensorSingleCollapse, singleComplex, ιTensorObj]

lemma tensorSingleCollapse_inclusion (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R) (n : ℕ) :
    tensorSingleCollapse K N n ≫ tensorSingleInclusion K N n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    simp [tensorSingleCollapse, tensorSingleInclusion, singleComplex, ιTensorObj]
  · exact ((tensorLeft (K.X p)).map_isZero
      (isZero_single_obj_X (down ℕ) 0 N q hq)).eq_of_src _ _

lemma tensorSingleInclusion_comm (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R)
    (i j : ℕ) (hij : (down ℕ).Rel i j) :
    tensorSingleInclusion K N i ≫ (HomologicalComplex.tensorObj K (singleComplex N)).d i j =
      (K.d i j ▷ N) ≫ tensorSingleInclusion K N j := by
  simp only [tensorSingleInclusion, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    ιTensorObj]
  erw [mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  erw [mapBifunctor.d₂_eq_zero _ _ _ _ i 0 j (by simp [ComplexShape.down, ComplexShape.down'])]
  simp only [comp_zero, add_zero]
  erw [mapBifunctor.d₁_eq _ _ _ _ hij 0 j (by simp [ComplexShape.π])]
  dsimp
  simp [ComplexShape.ε₁_def, Category.assoc]

/-- Tensoring a single complex on the right is termwise tensoring on the right. -/
def tensorSingleIso (K : ChainComplex (ModuleCat R) ℕ) (N : ModuleCat.{u} R) :
    HomologicalComplex.tensorObj K (singleComplex N) ≅ ((tensorRight N).mapHomologicalComplex (down ℕ)).obj K :=
  (Hom.isoOfComponents (fun n ↦
    { hom := tensorSingleInclusion K N n
      inv := tensorSingleCollapse K N n
      hom_inv_id := tensorSingleInclusion_collapse K N n
      inv_hom_id := tensorSingleCollapse_inclusion K N n })
    (fun i j h ↦ tensorSingleInclusion_comm K N i j h)).symm

@[simp] theorem singleTensorIso_hom_f (M : ModuleCat.{u} R)
    (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    (singleTensorIso M K).hom.f n = singleTensorCollapse M K n := rfl

@[simp] theorem singleTensorIso_inv_f (M : ModuleCat.{u} R)
    (K : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    (singleTensorIso M K).inv.f n = singleTensorInclusion M K n := rfl

@[simp] theorem tensorSingleIso_hom_f (K : ChainComplex (ModuleCat R) ℕ)
    (N : ModuleCat.{u} R) (n : ℕ) :
    (tensorSingleIso K N).hom.f n = tensorSingleCollapse K N n := rfl

@[simp] theorem tensorSingleIso_inv_f (K : ChainComplex (ModuleCat R) ℕ)
    (N : ModuleCat.{u} R) (n : ℕ) :
    (tensorSingleIso K N).inv.f n = tensorSingleInclusion K N n := rfl

/-- Composition of tensor chain maps, computed on the total-complex summands. -/
theorem tensorHom_comp {K K' K'' L L' L'' : ChainComplex (ModuleCat R) ℕ}
    (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    HomologicalComplex.tensorHom f g ≫ HomologicalComplex.tensorHom f' g' =
      HomologicalComplex.tensorHom (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.tensorHom, Category.assoc,
    ι_mapBifunctorMap_assoc, ι_mapBifunctorMap]
  dsimp
  simp [Category.assoc, whisker_exchange_assoc]

/-- The single-on-the-left tensor collapse is natural in both inputs. -/
theorem singleTensorIso_naturality {M M' : ModuleCat.{u} R}
    {K K' : ChainComplex (ModuleCat R) ℕ} (f : M ⟶ M') (g : K ⟶ K') :
    HomologicalComplex.tensorHom ((ChainComplex.single₀ (ModuleCat R)).map f) g ≫
        (singleTensorIso M' K').hom =
      (singleTensorIso M K).hom ≫
        (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map f) _).app K ≫
        ((tensorLeft M').mapHomologicalComplex _).map g := by
  apply (cancel_epi (singleTensorIso M K).inv).1
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f, singleTensorIso_inv_f, Category.assoc]
  simp [singleTensorInclusion, singleTensorIso, singleTensorCollapse, singleComplex,
    HomologicalComplex.tensorHom, ιTensorObj, Category.assoc,
    ← MonoidalCategory.tensorHom_def]

/-- The single-on-the-right tensor collapse is natural in both inputs. -/
theorem tensorSingleIso_naturality {K K' : ChainComplex (ModuleCat R) ℕ}
    {N N' : ModuleCat.{u} R} (f : K ⟶ K') (g : N ⟶ N') :
    HomologicalComplex.tensorHom f ((ChainComplex.single₀ (ModuleCat R)).map g) ≫
        (tensorSingleIso K' N').hom =
      (tensorSingleIso K N).hom ≫
        ((tensorRight N).mapHomologicalComplex _).map f ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat R)).map g) _).app K' := by
  apply (cancel_epi (tensorSingleIso K N).inv).1
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f, tensorSingleIso_inv_f, Category.assoc]
  simp [tensorSingleInclusion, tensorSingleIso, tensorSingleCollapse, singleComplex,
    HomologicalComplex.tensorHom, ιTensorObj, Category.assoc,
    ← MonoidalCategory.tensorHom_def]

end TensorSingle
end ModuleCat.TorBalance

namespace CategoryTheory.ModuleCat.Tor


variable {R : Type u} [CommRing R]

/-- The canonical projective resolution used by the tensor double complex. -/
abbrev torBalanceResolution (M : ModuleCat.{u} R) : ProjectiveResolution M :=
  projectiveResolution M

/-- The total tensor complex of two canonical projective resolutions. -/
noncomputable abbrev torBalanceTotal (M N : ModuleCat.{u} R) :
    ChainComplex (ModuleCat R) ℕ :=
  HomologicalComplex.tensorObj
    (torBalanceResolution M).complex (torBalanceResolution N).complex

/-- The row augmentation of the tensor total complex. -/
noncomputable abbrev torBalanceRowMap (M N : ModuleCat.{u} R) :
    torBalanceTotal M N ⟶
      HomologicalComplex.tensorObj
        ((ChainComplex.single₀ (ModuleCat R)).obj M)
        (torBalanceResolution N).complex :=
  HomologicalComplex.tensorHom (torBalanceResolution M).π
    (𝟙 (torBalanceResolution N).complex)

/-- The column augmentation of the tensor total complex. -/
noncomputable abbrev torBalanceColumnMap (M N : ModuleCat.{u} R) :
    torBalanceTotal M N ⟶
      HomologicalComplex.tensorObj
        (torBalanceResolution M).complex
        ((ChainComplex.single₀ (ModuleCat R)).obj N) :=
  HomologicalComplex.tensorHom (𝟙 (torBalanceResolution M).complex)
    (torBalanceResolution N).π

/-- The row augmentation is a quasi-isomorphism. -/
theorem torBalanceRow_quasiIso (M N : ModuleCat.{u} R) :
    QuasiIso (torBalanceRowMap M N) := by
  sorry

/-! The swap used here is built directly from the base-category braiding and the
Koszul sign.  In particular it does not use the unfinished braiding proofs for
the monoidal category of chain complexes. -/
section TensorSwap
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The Koszul interchange signs, with their compatibility proved locally. -/
@[implicit_reducible]
def balanceTotalSymmetry :
    TotalComplexShapeSymmetry (down ℕ) (down ℕ) (down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p p' h q
    have hp : p = p' + 1 := h.symm
    subst p
    simp only [ε₁_def, ε₂_def, ε_down_ℕ, mul_one]
    rw [Nat.add_mul, one_mul, pow_add, mul_comm]
  σ_ε₂ := by
    rintro p q q' h
    have hq : q = q' + 1 := h.symm
    subst q
    simp only [ε₁_def, ε₂_def, ε_down_ℕ, one_mul]
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_assoc, Int.units_mul_self, mul_one]

attribute [local instance 2000] balanceTotalSymmetry

/-- Braiding the tensor factors in each column of the flipped tensor bicomplex. -/
def balanceSwapColumnIso (K L : ChainComplex (ModuleCat R) ℕ) (q : ℕ) :
    (HomologicalComplex.Koszul.pointwiseSource (down ℕ) K L).X q ≅
      (HomologicalComplex.Koszul.pointwiseTarget (down ℕ) K L).X q :=
  Hom.isoOfComponents (fun p ↦ β_ (K.X p) (L.X q)) (fun p p' _ ↦ by
    exact (CategoryTheory.BraidedCategory.braiding_naturality_left (K.d p p') (L.X q)).symm)

/-- Braiding the tensor factors before totalizing. -/
def balanceSwapBicomplexIso (K L : ChainComplex (ModuleCat R) ℕ) :
    HomologicalComplex.Koszul.pointwiseSource (down ℕ) K L ≅
      HomologicalComplex.Koszul.pointwiseTarget (down ℕ) K L :=
  Hom.isoOfComponents (balanceSwapColumnIso K L) (fun q q' _ ↦ by
    apply HomologicalComplex.Hom.ext
    funext p
    exact (CategoryTheory.BraidedCategory.braiding_naturality_right (K.X p) (L.d q q')).symm)

/-- The explicit Koszul swap of two nonnegative module chain complexes. -/
noncomputable def torBalanceTensorSwapIso (K L : ChainComplex (ModuleCat R) ℕ) :
    HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K :=
  (HomologicalComplex.mapBifunctorFlipIso K L (curriedTensor (ModuleCat R)) (down ℕ)).symm ≪≫
    HomologicalComplex₂.total.mapIso (balanceSwapBicomplexIso K L) (down ℕ)

/-- On a tensor summand the swap is the module braiding multiplied by `(-1)^(p*q)`. -/
@[reassoc]
theorem ι_torBalanceTensorSwapIso_hom
    (K L : ChainComplex (ModuleCat R) ℕ) (p q n : ℕ) (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (torBalanceTensorSwapIso K L).hom.f n =
      ((-1 : ℤˣ) ^ (p * q)) •
        ((β_ (K.X p) (L.X q)).hom ≫ ιTensorObj L K q p n (by omega)) := by
  simp [torBalanceTensorSwapIso, ιTensorObj, Category.assoc,
    balanceSwapBicomplexIso, balanceSwapColumnIso, ComplexShape.σ, balanceTotalSymmetry]
  rfl

/-- The explicit Koszul swap commutes with tensor products of chain maps. -/
theorem torBalanceTensorSwapIso_naturality
    {K K' L L' : ChainComplex (ModuleCat R) ℕ} (f : K ⟶ K') (g : L ⟶ L') :
    HomologicalComplex.tensorHom f g ≫ (torBalanceTensorSwapIso K' L').hom =
      (torBalanceTensorSwapIso K L).hom ≫ HomologicalComplex.tensorHom g f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, Category.assoc, HomologicalComplex.tensorHom,
    ι_mapBifunctorMap_assoc, ι_torBalanceTensorSwapIso_hom_assoc,
    ι_torBalanceTensorSwapIso_hom]
  dsimp
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  simp only [ιTensorObj, ι_mapBifunctorMap, Category.assoc]
  simp only [curriedTensor_map_app, curriedTensor_obj_map]
  congr 1
  simpa only [Category.assoc, tensorHom_def, ιTensorObj] using
    congrArg (fun a ↦ a ≫ ιTensorObj L' K' q p n (by simpa [Nat.add_comm] using h))
      (CategoryTheory.BraidedCategory.braiding_naturality (f.f p) (g.f q))

end TensorSwap

/-- The column augmentation is a quasi-isomorphism. -/
theorem torBalanceColumn_quasiIso (M N : ModuleCat.{u} R) :
    QuasiIso (torBalanceColumnMap M N) := by
  letI : QuasiIso (torBalanceRowMap N M) := torBalanceRow_quasiIso N M
  have h := torBalanceTensorSwapIso_naturality
    (𝟙 (torBalanceResolution M).complex) (torBalanceResolution N).π
  have hcomp : QuasiIso (torBalanceColumnMap M N ≫
      (torBalanceTensorSwapIso (torBalanceResolution M).complex
        ((ChainComplex.single₀ (ModuleCat R)).obj N)).hom) := by
    rw [h]
    infer_instance
  letI := hcomp
  exact quasiIso_of_comp_right (torBalanceColumnMap M N)
    (torBalanceTensorSwapIso (torBalanceResolution M).complex
      ((ChainComplex.single₀ (ModuleCat R)).obj N)).hom

/-- The degreewise row/column homology comparison supplied by the two resolution augmentations.

Its source and target are the homology objects of the explicit row and column
models. The single-complex tensor collapse isomorphisms identify these complexes with
termwise tensor complexes; `ModuleCat.torBalanceObjIso` transports this comparison
to the two derived functor values.
-/
noncomputable def torBalanceModelHomologyIso (i : ℕ) (M N : ModuleCat.{u} R) :
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) i).obj
        (HomologicalComplex.tensorObj
          ((ChainComplex.single₀ (ModuleCat R)).obj M)
          (torBalanceResolution N).complex) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) i).obj
        (HomologicalComplex.tensorObj
          (torBalanceResolution M).complex
          ((ChainComplex.single₀ (ModuleCat R)).obj N)) := by
  letI : QuasiIso (torBalanceRowMap M N) := torBalanceRow_quasiIso M N
  letI : QuasiIso (torBalanceColumnMap M N) := torBalanceColumn_quasiIso M N
  exact (isoOfQuasiIsoAt (torBalanceRowMap M N) i).symm ≪≫
    isoOfQuasiIsoAt (torBalanceColumnMap M N) i

end CategoryTheory.ModuleCat.Tor

namespace ModuleCat

/-- The balance comparison between the values of Tor and Tor′, constructed from
both augmentations of the tensor of the canonical projective resolutions.
Invertibility is supplied by the two named augmentation quasi-isomorphism theorems;
the column theorem is deduced from the row theorem by the explicit Koszul swap. -/
noncomputable def torBalanceObjIso (R : Type u) [CommRing R] (i : ℕ)
    (M N : ModuleCat.{u} R) :
    ((CategoryTheory.Tor (ModuleCat R) i).obj M).obj N ≅
      ((CategoryTheory.Tor' (ModuleCat R) i).obj M).obj N :=
  (CategoryTheory.ModuleCat.Tor.torBalanceResolution N).isoLeftDerivedObj
      ((tensoringLeft (ModuleCat R)).obj M) i ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (down ℕ) i).mapIso
      (TorBalance.singleTensorIso M
        (CategoryTheory.ModuleCat.Tor.torBalanceResolution N).complex).symm ≪≫
    CategoryTheory.ModuleCat.Tor.torBalanceModelHomologyIso i M N ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (down ℕ) i).mapIso
      (TorBalance.tensorSingleIso
        (CategoryTheory.ModuleCat.Tor.torBalanceResolution M).complex N) ≪≫
    ((CategoryTheory.ModuleCat.Tor.torBalanceResolution M).isoLeftDerivedObj
      ((tensoringRight (ModuleCat R)).obj N) i).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The balance comparison commutes with a pair of module maps. -/
theorem torBalanceObjIso_naturality (R : Type u) [CommRing R] (i : ℕ)
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    (((CategoryTheory.Tor (ModuleCat R) i).map f).app N ≫
        ((CategoryTheory.Tor (ModuleCat R) i).obj M').map g) ≫
        (torBalanceObjIso R i M' N').hom =
      (torBalanceObjIso R i M N).hom ≫
        (((CategoryTheory.Tor' (ModuleCat R) i).map f).app N ≫
          ((CategoryTheory.Tor' (ModuleCat R) i).obj M').map g) := by
  let P := CategoryTheory.ModuleCat.Tor.torBalanceResolution M
  let P' := CategoryTheory.ModuleCat.Tor.torBalanceResolution M'
  let Q := CategoryTheory.ModuleCat.Tor.torBalanceResolution N
  let Q' := CategoryTheory.ModuleCat.Tor.torBalanceResolution N'
  let φ := ProjectiveResolution.lift f P P'
  let ψ := ProjectiveResolution.lift g Q Q'
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (down ℕ) i
  let l := (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat R)).map f) _).app Q.complex ≫
    ((tensorLeft M').mapHomologicalComplex _).map ψ
  let r := ((tensorRight N).mapHomologicalComplex _).map φ ≫
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat R)).map g) _).app P'.complex
  have a : CommSq (Q.isoLeftDerivedObj (tensorLeft M) i).hom
      (((CategoryTheory.Tor (ModuleCat R) i).map f).app N ≫
        ((CategoryTheory.Tor (ModuleCat R) i).obj M').map g)
      (H.map l) (Q'.isoLeftDerivedObj (tensorLeft M') i).hom := by
    constructor
    symm
    dsimp only [CategoryTheory.Tor, Functor.comp_map]
    rw [Category.assoc, ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      g Q Q' ψ (ProjectiveResolution.lift_commutes_zero g Q Q') (tensorLeft M') i]
    rw [ProjectiveResolution.leftDerived_app_eq _ Q i]
    simp only [l, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have b := (CommSq.mk (TorBalance.singleTensorIso_naturality f ψ).symm).map H
  have e := (CommSq.mk (TorBalance.tensorSingleIso_naturality φ g).symm).map H
  have z : CommSq (P.isoLeftDerivedObj (tensorRight N) i).hom
      (((CategoryTheory.Tor' (ModuleCat R) i).map f).app N ≫
        ((CategoryTheory.Tor' (ModuleCat R) i).obj M').map g)
      (H.map r) (P'.isoLeftDerivedObj (tensorRight N') i).hom := by
    constructor
    symm
    change ((tensorRight N).leftDerived i).map f ≫
      (NatTrans.leftDerived ((tensoringRight (ModuleCat R)).map g) i).app M' ≫
        (P'.isoLeftDerivedObj (tensorRight N') i).hom = _
    rw [ProjectiveResolution.leftDerived_app_eq _ P' i]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      f P P' φ (ProjectiveResolution.lift_commutes_zero f P P') (tensorRight N) i]
    simp only [r, Functor.map_comp, Category.assoc]
    rfl
  have row : CommSq (CategoryTheory.ModuleCat.Tor.torBalanceRowMap M N)
      (HomologicalComplex.tensorHom φ ψ)
      (HomologicalComplex.tensorHom ((ChainComplex.single₀ (ModuleCat R)).map f) ψ)
      (CategoryTheory.ModuleCat.Tor.torBalanceRowMap M' N') := by
    constructor
    dsimp only [CategoryTheory.ModuleCat.Tor.torBalanceRowMap]
    rw [TorBalance.tensorHom_comp, TorBalance.tensorHom_comp]
    simp only [Category.id_comp, Category.comp_id]
    rw [ProjectiveResolution.lift_commutes]
    rfl
  have col : CommSq (CategoryTheory.ModuleCat.Tor.torBalanceColumnMap M N)
      (HomologicalComplex.tensorHom φ ψ)
      (HomologicalComplex.tensorHom φ ((ChainComplex.single₀ (ModuleCat R)).map g))
      (CategoryTheory.ModuleCat.Tor.torBalanceColumnMap M' N') := by
    constructor
    dsimp only [CategoryTheory.ModuleCat.Tor.torBalanceColumnMap]
    rw [TorBalance.tensorHom_comp, TorBalance.tensorHom_comp]
    simp only [Category.id_comp, Category.comp_id]
    rw [ProjectiveResolution.lift_commutes]
    rfl
  letI := CategoryTheory.ModuleCat.Tor.torBalanceRow_quasiIso M N
  letI := CategoryTheory.ModuleCat.Tor.torBalanceRow_quasiIso M' N'
  letI := CategoryTheory.ModuleCat.Tor.torBalanceColumn_quasiIso M N
  letI := CategoryTheory.ModuleCat.Tor.torBalanceColumn_quasiIso M' N'
  have c : CommSq (isoOfQuasiIsoAt (CategoryTheory.ModuleCat.Tor.torBalanceRowMap M N) i).hom
      (H.map (HomologicalComplex.tensorHom φ ψ))
      (H.map (HomologicalComplex.tensorHom ((ChainComplex.single₀ (ModuleCat R)).map f) ψ))
      (isoOfQuasiIsoAt (CategoryTheory.ModuleCat.Tor.torBalanceRowMap M' N') i).hom :=
    row.map H
  have d : CommSq (isoOfQuasiIsoAt (CategoryTheory.ModuleCat.Tor.torBalanceColumnMap M N) i).hom
      (H.map (HomologicalComplex.tensorHom φ ψ))
      (H.map (HomologicalComplex.tensorHom φ ((ChainComplex.single₀ (ModuleCat R)).map g)))
      (isoOfQuasiIsoAt (CategoryTheory.ModuleCat.Tor.torBalanceColumnMap M' N') i).hom :=
    col.map H
  have binv := b.horiz_inv (f := H.mapIso (TorBalance.singleTensorIso M Q.complex))
    (i := H.mapIso (TorBalance.singleTensorIso M' Q'.complex))
  have w := ((((a.horiz_comp binv).horiz_comp c.horiz_inv).horiz_comp d).horiz_comp e).horiz_comp z.horiz_inv
  simpa only [torBalanceObjIso, CategoryTheory.ModuleCat.Tor.torBalanceModelHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    isoOfQuasiIsoAt_hom, Category.assoc] using w.w.symm

/-- The balance comparison commutes with maps in the first module variable. -/
theorem torBalanceObjIso_naturality_left (R : Type u) [CommRing R] (i : ℕ)
    {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    ((CategoryTheory.Tor (ModuleCat R) i).map f).app N ≫
        (torBalanceObjIso R i M' N).hom =
      (torBalanceObjIso R i M N).hom ≫
        ((CategoryTheory.Tor' (ModuleCat R) i).map f).app N := by
  have h := torBalanceObjIso_naturality R i f (𝟙 N)
  rw [((CategoryTheory.Tor (ModuleCat R) i).obj M').map_id,
    ((CategoryTheory.Tor' (ModuleCat R) i).obj M').map_id] at h
  simpa only [Category.comp_id] using h

/-- The balance comparison commutes with maps in the second module variable. -/
theorem torBalanceObjIso_naturality_right (R : Type u) [CommRing R] (i : ℕ)
    (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((CategoryTheory.Tor (ModuleCat R) i).obj M).map g ≫
        (torBalanceObjIso R i M N').hom =
      (torBalanceObjIso R i M N).hom ≫
        ((CategoryTheory.Tor' (ModuleCat R) i).obj M).map g := by
  have h := torBalanceObjIso_naturality R i (𝟙 M) g
  rw [(CategoryTheory.Tor (ModuleCat R) i).map_id,
    (CategoryTheory.Tor' (ModuleCat R) i).map_id] at h
  simpa only [NatTrans.id_app, Category.id_comp] using h

/-- Balancing Tor is natural in both module variables. Its components are the
canonical comparison obtained from the two tensor-resolution augmentations. -/
noncomputable def torBalancingIso (R : Type u) [CommRing R] (i : ℕ) :
    CategoryTheory.Tor (ModuleCat R) i ≅ CategoryTheory.Tor' (ModuleCat R) i :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ torBalanceObjIso R i M N)
      (fun g ↦ torBalanceObjIso_naturality_right R i M g))
    (fun f ↦ by
      apply NatTrans.ext
      funext N
      exact torBalanceObjIso_naturality_left R i f N)

@[simp] theorem torBalancingIso_hom_app_app (R : Type u) [CommRing R] (i : ℕ)
    (M N : ModuleCat.{u} R) :
    ((torBalancingIso R i).hom.app M).app N = (torBalanceObjIso R i M N).hom := rfl

@[simp] theorem torBalancingIso_inv_app_app (R : Type u) [CommRing R] (i : ℕ)
    (M N : ModuleCat.{u} R) :
    ((torBalancingIso R i).inv.app M).app N = (torBalanceObjIso R i M N).inv := rfl

end ModuleCat

namespace CategoryTheory.ModuleCat.Tor

/-! The original candidate name lived in this namespace.  Keep this explicit
compatibility alias while making the actual owner the root `ModuleCat`
namespace declaration above; both names therefore expose the same canonical
Tor/Tor′ comparison. -/
noncomputable abbrev torBalanceObjIso (R : Type u) [CommRing R] (i : ℕ)
    (M N : _root_.ModuleCat.{u} R) :
    ((CategoryTheory.Tor (_root_.ModuleCat R) i).obj M).obj N ≅
      ((CategoryTheory.Tor' (_root_.ModuleCat R) i).obj M).obj N :=
  _root_.ModuleCat.torBalanceObjIso R i M N

end CategoryTheory.ModuleCat.Tor
