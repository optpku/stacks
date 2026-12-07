module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Resolution
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.AttachmentColimit

/-!
# Private proposal: a specified functorial property-P resolution

The constructor here is separate from the existing owner's Resolution file. It uses the
actual free-cell tower and the actual degreewise quotient, not `Resolution.nonempty`.
The remaining obligations are equations, exactness, admissibility, and the quasi-isomorphism
of this specified augmentation. No data is supplied by any of those propositions.
-/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

/-- A concrete zero stage, presented as the direct sum of the empty family. -/
abbrev emptyStage (A : CochainDGAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v} A :=
  freeCells (fun i : PEmpty.{v + 1} ↦ PEmpty.elim i)

/-- The filtration starts with zero, followed by the recursively constructed attachment stages. -/
def filteredStage (M : DifferentialGradedModule.{u, v} A) :
    ℕ → DifferentialGradedModule.{u, v} A
  | 0 => emptyStage A
  | n + 1 => (stage M n).obj

/-- Filtration transitions: the zero map first, then the actual stage inclusions. -/
def filteredStep (M : DifferentialGradedModule.{u, v} A) :
    ∀ n, filteredStage M n ⟶ filteredStage M (n + 1)
  | 0 => 0
  | n + 1 => step M n

/-- The successive piece in the first row is the initial free module; later rows use new cells. -/
def filteredPiece (M : DifferentialGradedModule.{u, v} A) :
    ℕ → DifferentialGradedModule.{u, v} A
  | 0 => initial M
  | n + 1 => newCells (stage M n).π

/-- All piece presentations contain both actual arrows of the concrete coproduct isomorphism. -/
def filteredPieceData (M : DifferentialGradedModule.{u, v} A) :
    ∀ n, Piece A (filteredPiece M n)
  | 0 => initialPiece M
  | n + 1 => successorPiece M n

/-- Actual quotient projections, including the identity in the initial row. -/
def filteredProjection (M : DifferentialGradedModule.{u, v} A) :
    ∀ n, filteredStage M (n + 1) ⟶ filteredPiece M n
  | 0 => 𝟙 (initial M)
  | n + 1 => stepProjection M n

/-- The displayed inclusions and quotient projections compose to zero. -/
theorem filtered_zero_comp (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    filteredStep M n ≫ filteredProjection M n = 0 := by
  cases n with
  | zero => exact zero_comp
  | succ n => exact step_projection_zero M n

/-- Actual filtration cocone maps into the quotient colimit. -/
def filtrationToCocone (M : DifferentialGradedModule.{u, v} A) :
    Functor.ofSequence (filteredStep M) ⟶ (Functor.const ℕ).obj (omegaObj M) :=
  NatTrans.ofSequence (fun n ↦ match n with | 0 => 0 | n + 1 => omegaι M n)
    (by
      intro n
      rw [Functor.ofSequence_map_homOfLE_succ]
      cases n with
      | zero =>
        change (0 : emptyStage A ⟶ initial M) ≫ omegaι M 0 = 0 ≫ 𝟙 _
        rw [Category.comp_id, zero_comp]
      | succ n =>
        change step M n ≫ omegaι M (n + 1) = omegaι M n ≫ 𝟙 _
        rw [Category.comp_id]
        exact step_omegaι M n)

/-- The specified empty direct sum is a zero object. -/
theorem emptyStage_isZero : IsZero (emptyStage A) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply Coproduct.hom_ext
  intro i
  exact i.elim

/-- Restricting a filtration cocone to the positive stages gives a compatible tower family. -/
theorem filtration_cocone_compatible (M : DifferentialGradedModule.{u, v} A)
    (S : Cocone (Functor.ofSequence (filteredStep M))) (k : ℕ) :
    step M k ≫ S.ι.app (k + 1 + 1) = S.ι.app (k + 1) := by
  have h := S.w (homOfLE (Nat.le_add_right (k + 1) 1))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

/-- The supplied quotient has an actual descent from any filtration cocone. -/
def filtrationIsColimit (M : DifferentialGradedModule.{u, v} A) :
    IsColimit (Cocone.mk (omegaObj M) (filtrationToCocone M)) where
  desc S := omegaDesc M S.pt (fun k ↦ S.ι.app (k + 1))
    (filtration_cocone_compatible M S)
  fac S n := by
    cases n with
    | zero => exact (emptyStage_isZero (A := A)).eq_of_src _ _
    | succ n =>
      change sumInclusion M n ≫ (sumToOmega M ≫ omegaDesc M S.pt
        (fun k ↦ S.ι.app (k + 1)) (filtration_cocone_compatible M S)) = S.ι.app (n + 1)
      have h : sumToOmega M ≫ omegaDesc M S.pt
          (fun k ↦ S.ι.app (k + 1)) (filtration_cocone_compatible M S) =
          Coproduct.desc (fun k ↦ (stage M k).obj) (fun k ↦ S.ι.app (k + 1)) := by
        rfl
      rw [h]
      exact Coproduct.ι_desc _ _ n
  uniq S m hm := by
    have hsum : sumToOmega M ≫ m =
        Coproduct.desc (fun k ↦ (stage M k).obj) (fun k ↦ S.ι.app (k + 1)) := by
      apply Coproduct.hom_ext
      intro k
      exact (hm (k + 1)).trans (Coproduct.ι_desc (fun k ↦ (stage M k).obj)
        (fun k ↦ S.ι.app (k + 1)) k).symm
    apply DifferentialGradedModule.hom_ext
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact congrArg (fun f ↦ f.hom n y) hsum

/-- The genuine property-P filtration, with all stage, projection, cocone, descent and piece data
specified independently of existence claims. -/
def omegaFiltration (M : DifferentialGradedModule.{u, v} A) :
    Filtration A (omegaObj M) where
  stage := filteredStage M
  step := filteredStep M
  toCocone := filtrationToCocone M
  isColimit := filtrationIsColimit M
  stageZero := emptyStage_isZero
  piece := filteredPiece M
  projection := filteredProjection M
  zero_comp := filtered_zero_comp M
  shortExact n := by
    cases n with
    | zero =>
      exact (show (ShortComplex.mk (filteredStep M 0) (filteredProjection M 0)
        (filtered_zero_comp M 0)).Splitting from
        { r := 0
          s := 𝟙 (initial M)
          f_r := (emptyStage_isZero (A := A)).eq_of_src _ _
          s_g := Category.id_comp _
          id := by
            change 0 + (𝟙 (initial M)) ≫ 𝟙 (initial M) = 𝟙 (initial M)
            rw [zero_add, Category.id_comp] }).shortExact
    | succ n => exact step_shortExact M n
  step_mem n := by
    cases n with
    | zero =>
      change IsSplitMono ((forgetToGraded A).map (0 : emptyStage A ⟶ initial M))
      refine ⟨⟨0, ?_⟩⟩
      exact ((forgetToGraded A).map_isZero (emptyStage_isZero (A := A))).eq_of_src _ _
    | succ n => exact step_admissible M n
  piece_mem n := ⟨filteredPieceData M n⟩
  pieceData := filteredPieceData M

/-- Lift a target cycle by its actual initial generator and then include it in the quotient. -/
def liftTargetCycle (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (m : M.X n) (hm : M.d n m = 0) : (omegaObj M).X n :=
  (omegaι M 0).hom n (cellGenerator (fun i : CycleIndex M ↦ i.1) ⟨n,m,hm⟩)

/-- The all-cycles initial stage gives a specified lift of every target cycle. -/
theorem liftTargetCycle_closed (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (m : M.X n) (hm : M.d n m = 0) :
    (omegaObj M).d n (liftTargetCycle M n m hm) = 0 := by
  change (omegaObj M).d n ((omegaι M 0).hom n
    (cellGenerator (fun i : CycleIndex M ↦ i.1) ⟨n, m, hm⟩)) = 0
  rw [← (omegaι M 0).comm_d n]
  change (omegaι M 0).hom (n + 1)
    ((initial M).d n (cellCoeff (fun i : CycleIndex M ↦ i.1) n
      ⟨n, m, hm⟩ (cellUnit (fun i : CycleIndex M ↦ i.1) ⟨n, m, hm⟩))) = 0
  rw [free_d_cellCoeff]
  have algebra_d_cast {i j : ℤ} (h : i = j) (a : A.X i) :
      A.d j (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) a) =
        cast (congrArg (fun n : ℤ ↦ (A.X (n + 1) : Type v)) h) (A.d i a) := by
    cases h
    rfl
  have castLinearMap_apply {P N N' : ModuleCat.{v} R}
      (h : N = N') (f : P →ₗ[R] N) (x : P) :
      ModuleCat.castLinearMap h f x =
        cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
    cases h
    rfl
  have cast_module_zero {N N' : ModuleCat.{v} R} (h : N = N') :
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (0 : N) = (0 : N') := by
    cases h
    rfl
  have h : A.d (n + -n) (cellUnit (fun i : CycleIndex M ↦ i.1)
      ⟨n, m, hm⟩) = 0 := by
    unfold cellUnit
    rw [algebra_d_cast (add_neg_cancel n).symm, CochainDGAlgebra.d_one_eq_zero]
    exact cast_module_zero (congrArg A.X (by omega : 0 + 1 = n + -n + 1))
  change (omegaι M 0).hom (n + 1)
    (cellCoeff (fun i : CycleIndex M ↦ i.1) (n + 1) ⟨n, m, hm⟩
      (ModuleCat.castLinearMap
        (congrArg A.X (DifferentialGradedModule.shift_d_index n (-n)))
        (((-n).negOnePow : R) • (A.d (n + -n)).hom)
        (cellUnit (fun i : CycleIndex M ↦ i.1) ⟨n, m, hm⟩))) = 0
  rw [castLinearMap_apply]
  change (omegaι M 0).hom (n + 1)
    (cellCoeff (fun i : CycleIndex M ↦ i.1) (n + 1) ⟨n, m, hm⟩
      (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v))
        (DifferentialGradedModule.shift_d_index n (-n)))
        (((-n).negOnePow : R) • (A.d (n + -n) (cellUnit
          (fun i : CycleIndex M ↦ i.1) ⟨n, m, hm⟩))))) = 0
  rw [h, smul_zero,
    cast_module_zero (congrArg A.X (DifferentialGradedModule.shift_d_index n (-n))),
    map_zero]
  exact map_zero ((omegaι M 0).hom (n + 1))

/-- The actual lifted cycle maps to the prescribed target cycle. -/
theorem liftTargetCycle_π (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (m : M.X n) (hm : M.d n m = 0) :
    (omegaπ M).hom n (liftTargetCycle M n m hm) = m := by
  change (omegaι M 0 ≫ omegaπ M).hom n
    (cellGenerator (fun i : CycleIndex M ↦ i.1) ⟨n, m, hm⟩) = m
  rw [omegaι_π]
  exact initialπ_cellGenerator M ⟨n, m, hm⟩

/-- Kill a quotient cycle with prescribed target boundary by its actual pair generator in the
next stage. The only representative choice is the native, fully defined quotient representative. -/
def killCycle (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X (n + 1)) (hx : (omegaObj M).d (n + 1) x = 0)
    (m : M.X n) (hm : (omegaπ M).hom (n + 1) x = M.d n m) : (omegaObj M).X n :=
  let r := omegaRepresentative M (n + 1) x
  let i : AttachIndex (stage M r.1).π :=
    { degree := n
      cycle := r.2
      closed := omegaRepresentative_closed M (n + 1) x hx
      image := m
      boundary := by
        have hπ := congrArg (fun f ↦ f.hom (n + 1) r.2) (omegaι_π M r.1)
        change (omegaπ M).hom (n + 1) ((omegaι M r.1).hom (n + 1) r.2) =
          (stage M r.1).π.hom (n + 1) r.2 at hπ
        rw [omegaRepresentative_spec] at hπ
        exact hπ.symm.trans hm }
  (omegaι M (r.1 + 1)).hom n (attachedGenerator (stage M r.1).π i)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed killer has boundary exactly the given cycle. -/
theorem d_killCycle (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X (n + 1)) (hx : (omegaObj M).d (n + 1) x = 0)
    (m : M.X n) (hm : (omegaπ M).hom (n + 1) x = M.d n m) :
    (omegaObj M).d n (killCycle M n x hx m hm) = x := by
  let r := omegaRepresentative M (n + 1) x
  let i : AttachIndex (stage M r.1).π :=
    { degree := n
      cycle := r.2
      closed := omegaRepresentative_closed M (n + 1) x hx
      image := m
      boundary := by
        have hπ := congrArg (fun f ↦ f.hom (n + 1) r.2) (omegaι_π M r.1)
        change (omegaπ M).hom (n + 1) ((omegaι M r.1).hom (n + 1) r.2) =
          (stage M r.1).π.hom (n + 1) r.2 at hπ
        rw [omegaRepresentative_spec] at hπ
        exact hπ.symm.trans hm }
  change (omegaObj M).d n ((omegaι M (r.1 + 1)).hom n
    (attachedGenerator (stage M r.1).π i)) = x
  calc
    _ = (omegaι M (r.1 + 1)).hom (n + 1)
        ((attach (stage M r.1).π).d n (attachedGenerator (stage M r.1).π i)) :=
      ((omegaι M (r.1 + 1)).comm_d n _).symm
    _ = (omegaι M (r.1 + 1)).hom (n + 1)
        ((inclusion (stage M r.1).π).hom (n + 1) r.2) :=
      congrArg ((omegaι M (r.1 + 1)).hom (n + 1)) (d_attachedGenerator _ i)
    _ = (omegaι M r.1).hom (n + 1) r.2 :=
      congrArg (fun f ↦ f.hom (n + 1) r.2) (step_omegaι M r.1)
    _ = x := omegaRepresentative_spec M (n + 1) x

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed killer maps to the supplied target primitive. -/
theorem π_killCycle (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X (n + 1)) (hx : (omegaObj M).d (n + 1) x = 0)
    (m : M.X n) (hm : (omegaπ M).hom (n + 1) x = M.d n m) :
    (omegaπ M).hom n (killCycle M n x hx m hm) = m := by
  let r := omegaRepresentative M (n + 1) x
  let i : AttachIndex (stage M r.1).π :=
    { degree := n
      cycle := r.2
      closed := omegaRepresentative_closed M (n + 1) x hx
      image := m
      boundary := by
        have hπ := congrArg (fun f ↦ f.hom (n + 1) r.2) (omegaι_π M r.1)
        change (omegaπ M).hom (n + 1) ((omegaι M r.1).hom (n + 1) r.2) =
          (stage M r.1).π.hom (n + 1) r.2 at hπ
        rw [omegaRepresentative_spec] at hπ
        exact hπ.symm.trans hm }
  change (omegaι M (r.1 + 1) ≫ omegaπ M).hom n
    (attachedGenerator (stage M r.1).π i) = m
  rw [omegaι_π]
  exact π_attachedGenerator (stage M r.1).π i

/-- The fixed augmentation is a quasi-isomorphism: every target cycle appears initially and
every cycle whose image is a boundary is killed at the next stage. -/
theorem omegaπ_quasiIso (M : DifferentialGradedModule.{u, v} A) :
    quasiIso A ((toK A).map (omegaπ M)) := by
  intro n
  have hcycles : Epi (HomologicalComplex.cyclesMap (Hom.toCochainMap (omegaπ M)) n) := by
    apply (ModuleCat.epi_iff_surjective _).2
    intro z
    let zval := (M.toCochainComplex.iCycles n) z
    have hzval : M.d n zval = 0 := by
      have hz := ConcreteCategory.congr_hom
        (M.toCochainComplex.iCycles_d n (n + 1)) z
      change (M.toCochainComplex.d n (n + 1)).hom
          ((M.toCochainComplex.iCycles n).hom z) = 0 at hz
      rw [DifferentialGradedModule.toCochainComplex_d] at hz
      change M.d n ((M.toCochainComplex.iCycles n).hom z) = 0 at hz
      simpa only [zval] using hz
    let x : (omegaObj M).cycles n :=
      (omegaObj M).toCochainComplex.cyclesMk
        (liftTargetCycle M n zval hzval) (n + 1) (by simp) (by
          have hc := liftTargetCycle_closed M n zval hzval
          rw [DifferentialGradedModule.toCochainComplex_d,
            ModuleCat.forget₂_map]
          change (omegaObj M).d n (liftTargetCycle M n zval hzval) = 0
          exact hc)
    refine ⟨x, ?_⟩
    apply (ModuleCat.mono_iff_injective (M.toCochainComplex.iCycles n)).1 inferInstance
    rw [← ConcreteCategory.comp_apply,
      HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]
    have hx : ((omegaObj M).toCochainComplex.iCycles n).hom x =
        liftTargetCycle M n zval hzval := by
      have hclosed :
          ((forget₂ (ModuleCat R) Ab).map
            ((omegaObj M).toCochainComplex.d n (n + 1)))
              (liftTargetCycle M n zval hzval) = 0 := by
        rw [DifferentialGradedModule.toCochainComplex_d,
          ModuleCat.forget₂_map]
        change (omegaObj M).d n (liftTargetCycle M n zval hzval) = 0
        exact liftTargetCycle_closed M n zval hzval
      have hx' :=
        (HomologicalComplex.i_cyclesMk (omegaObj M).toCochainComplex
          (liftTargetCycle M n zval hzval) (n + 1) (by simp) hclosed)
      change ((omegaObj M).toCochainComplex.iCycles n).hom x =
        liftTargetCycle M n zval hzval at hx'
      simpa only [x] using hx'
    rw [hx, DifferentialGradedModule.Hom.toCochainMap_f]
    change (omegaπ M).hom n (liftTargetCycle M n zval hzval) =
      (M.toCochainComplex.iCycles n) z
    rw [liftTargetCycle_π M n zval hzval]
  have hb (K : CochainComplex (ModuleCat.{v} R) ℤ) (q : ℤ)
      (c : K.cycles q) :
      K.homologyπ q c = 0 ↔
        ∃ w : K.X ((ComplexShape.up ℤ).prev q),
          K.d ((ComplexShape.up ℤ).prev q) q w = K.iCycles q c := by
    have he := ConcreteCategory.congr_hom (K.homology_π_ι q) c
    simp only [ModuleCat.comp_apply] at he
    constructor
    · intro hz
      apply ((K.sc q).moduleCat_pOpcycles_eq_zero_iff
        ((K.iCycles q) c)).mp
      change K.pOpcycles q (K.iCycles q c) = 0
      rw [← he, hz, map_zero]
    · intro hz
      apply (ModuleCat.mono_iff_injective (K.homologyι q)).mp inferInstance
      rw [map_zero, he]
      exact ((K.sc q).moduleCat_pOpcycles_eq_zero_iff
        ((K.iCycles q) c)).mpr hz
  have hb' (K : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ)
      (c : K.cycles (p + 1)) :
      K.homologyπ (p + 1) c = 0 ↔
        ∃ w : K.X p, K.d p (p + 1) w = K.iCycles (p + 1) c := by
    have hp : (ComplexShape.up ℤ).prev (p + 1) = p :=
      (ComplexShape.up ℤ).prev_eq'
        (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
    have hP := congrArg (fun i : ℤ =>
      ∃ w : K.X i, K.d i (p + 1) w = K.iCycles (p + 1) c) hp
    exact (hb K (p + 1) c).trans ⟨Eq.mp hP, Eq.mpr hP⟩
  have hstrict :
      IsIso (HomologicalComplex.homologyMap
        (Hom.toCochainMap (omegaπ M)) n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have hker : ∀ z,
        HomologicalComplex.homologyMap
            (Hom.toCochainMap (omegaπ M)) n z = 0 → z = 0 := by
      intro z hz
      obtain ⟨p, rfl⟩ : ∃ p : ℤ, n = p + 1 :=
        ⟨n - 1, by omega⟩
      obtain ⟨c, rfl⟩ :=
        (ModuleCat.epi_iff_surjective
          ((omegaObj M).toCochainComplex.homologyπ (p + 1))).mp
          inferInstance z
      have hc : M.toCochainComplex.homologyπ (p + 1)
          (HomologicalComplex.cyclesMap
            (Hom.toCochainMap (omegaπ M)) (p + 1) c) = 0 := by
        exact (ConcreteCategory.congr_hom
          (HomologicalComplex.homologyπ_naturality
            (Hom.toCochainMap (omegaπ M)) (p + 1)) c).symm.trans hz
      obtain ⟨w, hw⟩ :=
        (hb' M.toCochainComplex p _).mp hc
      have hw' : M.d p w =
          (omegaπ M).hom (p + 1)
            ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c) := by
        have hw0 := hw.trans (ConcreteCategory.congr_hom
          (HomologicalComplex.cyclesMap_i
            (Hom.toCochainMap (omegaπ M)) (p + 1)) c)
        rw [DifferentialGradedModule.toCochainComplex_d,
          DifferentialGradedModule.Hom.toCochainMap_f] at hw0
        change M.d p w = (omegaπ M).hom (p + 1)
            ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c) at hw0
        exact hw0
      have hcycle : (omegaObj M).d (p + 1)
          ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c) = 0 := by
        have h := ConcreteCategory.congr_hom
          ((omegaObj M).toCochainComplex.iCycles_d (p + 1) (p + 1 + 1)) c
        change ((omegaObj M).toCochainComplex.d (p + 1) (p + 1 + 1)).hom
            ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c) = 0 at h
        rw [DifferentialGradedModule.toCochainComplex_d] at h
        change (omegaObj M).d (p + 1)
            ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c) = 0 at h
        exact h
      exact (hb' (omegaObj M).toCochainComplex p c).mpr
        (let y := killCycle M p
          ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c)
          hcycle w hw'.symm
         ⟨y, by
            have hy := d_killCycle M p
              ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c)
              hcycle w hw'.symm
            change ((omegaObj M).toCochainComplex.d p (p + 1)).hom y =
              ((ConcreteCategory.hom ((omegaObj M).toCochainComplex.iCycles (p + 1))) c)
            rw [DifferentialGradedModule.toCochainComplex_d]
            exact hy⟩)
    constructor
    · intro x y hxy
      apply sub_eq_zero.mp
      exact hker (x - y) (by simpa only [map_sub, hxy, sub_self])
    · intro z
      obtain ⟨c, rfl⟩ :=
        (ModuleCat.epi_iff_surjective
          (M.toCochainComplex.homologyπ n)).mp inferInstance z
      have hc : M.d n ((M.iCycles n) c) = 0 := by
        have h := ConcreteCategory.congr_hom
          (M.toCochainComplex.iCycles_d n (n + 1)) c
        change (M.toCochainComplex.d n (n + 1)).hom
            ((M.toCochainComplex.iCycles n).hom c) = 0 at h
        rw [DifferentialGradedModule.toCochainComplex_d] at h
        change M.d n ((M.iCycles n) c) = 0 at h
        exact h
      let x : (omegaObj M).cycles n :=
        (omegaObj M).toCochainComplex.cyclesMk
          (liftTargetCycle M n ((M.iCycles n) c) hc)
          (n + 1) (by simp) (by
            rw [DifferentialGradedModule.toCochainComplex_d,
              ModuleCat.forget₂_map]
            change (omegaObj M).d n
                (liftTargetCycle M n ((M.iCycles n) c) hc) = 0
            exact liftTargetCycle_closed M n
              ((M.iCycles n) c) hc)
      have hx : ((omegaObj M).toCochainComplex.iCycles n).hom x =
          liftTargetCycle M n ((M.iCycles n) c) hc := by
        have hclosed :
            ((forget₂ (ModuleCat R) Ab).map
              ((omegaObj M).toCochainComplex.d n (n + 1)))
                (liftTargetCycle M n ((M.iCycles n) c) hc) = 0 := by
          rw [DifferentialGradedModule.toCochainComplex_d,
            ModuleCat.forget₂_map]
          change (omegaObj M).d n
              (liftTargetCycle M n ((M.iCycles n) c) hc) = 0
          exact liftTargetCycle_closed M n
            ((M.iCycles n) c) hc
        have hx' :=
          (HomologicalComplex.i_cyclesMk (omegaObj M).toCochainComplex
            (liftTargetCycle M n ((M.iCycles n) c) hc)
            (n + 1) (by simp) hclosed)
        change ((omegaObj M).toCochainComplex.iCycles n).hom x =
          liftTargetCycle M n ((M.iCycles n) c) hc at hx'
        simpa only [x] using hx'
      have hmap :
          HomologicalComplex.cyclesMap
              (Hom.toCochainMap (omegaπ M)) n x = c := by
        apply (ModuleCat.mono_iff_injective
          (M.toCochainComplex.iCycles n)).1 inferInstance
        change (M.toCochainComplex.iCycles n)
            (HomologicalComplex.cyclesMap
              (Hom.toCochainMap (omegaπ M)) n x) =
          (M.toCochainComplex.iCycles n) c
        rw [← ConcreteCategory.comp_apply,
          HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
          hx, DifferentialGradedModule.Hom.toCochainMap_f]
        change (omegaπ M).hom n
            (liftTargetCycle M n ((M.iCycles n) c) hc) = (M.iCycles n) c
        rw [liftTargetCycle_π]
      refine ⟨(omegaObj M).toCochainComplex.homologyπ n x, ?_⟩
      rw [← ConcreteCategory.comp_apply,
        HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply,
        hmap]
  letI := hcycles
  letI := hstrict
  haveI : IsIso ((DifferentialGradedModule.homologyFunctor A n).map
      (omegaπ M)) := by
    change IsIso (HomologicalComplex.homologyMap (Hom.toCochainMap (omegaπ M)) n)
    exact hstrict
  have hDG : IsIso ((DifferentialGradedModule.homologyFunctor A n).map
      (omegaπ M)) := inferInstance
  have hcomp : IsIso
      ((Homotopy.homologyFunctor A n).map ((toK A).map (omegaπ M)) ≫
        (Homotopy.homologyIso A M n).hom) := by
    rw [Homotopy.homologyIso_hom_naturality]
    change IsIso ((Homotopy.homologyIso A (omegaObj M) n).hom ≫
      (DifferentialGradedModule.homologyFunctor A n).map (omegaπ M))
    exact IsIso.comp_isIso'
      (Homotopy.homologyIso A (omegaObj M) n).isIso_hom hDG
  exact IsIso.of_isIso_comp_right
    ((Homotopy.homologyFunctor A n).map ((toK A).map (omegaπ M)))
    (Homotopy.homologyIso A M n).hom


/-- The private proposed constructor, with an actual object, augmentation and filtration. -/
def resolution (M : DifferentialGradedModule.{u, v} A) : Resolution A M where
  obj := omegaObj M
  π := omegaπ M
  filtration := omegaFiltration M
  quasiIso_π := omegaπ_quasiIso M

/-- The constructor's augmentation has exactly the specified quotient components. -/
theorem resolution_π (M : DifferentialGradedModule.{u, v} A) :
    (resolution M).π = omegaπ M := rfl


end DifferentialGradedModule.PropertyP.PrivateConstruction
